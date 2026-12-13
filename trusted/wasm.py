"""Locate and quote a checked Wasm32 function from a goosew library build.

The Bend encoder checks the quoted instruction tree against the raw bytes.
The section boundaries, symbol association, function type and ABI are trusted.
"""

from dataclasses import dataclass
from itertools import product
from pathlib import Path

from .capture import TYPES


def expect(ok, why):
    if not ok:
        raise ValueError(f"Wasm capture: {why}")


class Reader:
    def __init__(self, data, base=0):
        self.data = data
        self.base = base
        self.i = 0

    def take(self, n):
        i = self.i
        self.i += n
        expect(self.i <= len(self.data), "incomplete binary")
        return self.data[i:self.i]

    def byte(self):
        return self.take(1)[0]

    def u32(self):
        n = 0
        for bit in range(0, 35, 7):
            x = self.byte()
            n |= (x & 127) << bit
            if x < 128:
                expect(n < 2**32, "invalid u32")
                return n
        raise ValueError("Wasm capture: unterminated u32")

    def vector(self):
        return self.take(self.u32())

    def part(self):
        n = self.u32()
        return Reader(self.take(n), self.base + self.i - n)

    def done(self):
        expect(self.i == len(self.data), "trailing bytes in section")


def locate(ir, capture, source, stats, module):
    """Match the order of ordinary functions in goosew's cg_collect."""
    root = capture.evidence["root"]
    ordinary = {}
    for entry in stats["function_names"]:
        index = entry["id"]
        if index <= root:
            n = ir["nodes"][index]
            if n["kind"] in (3, 43) and n["flags"] & (8 | 128 | 256) == 256:
                ordinary[index] = entry
    name = capture.evidence["function"]
    expect(root in ordinary and ordinary[root]["name"] == name
           and Path(ordinary[root]["source"]).resolve() == source, "function not found in build")
    rank = len(ordinary) - 1
    r = Reader(module)
    expect(r.take(8) == b"\0asm\1\0\0\0", "expected Wasm v1")
    sections = {}
    while r.i < len(module):
        kind = r.byte()
        section = r.part()
        if kind != 0:
            expect(kind not in sections, "duplicate section")
            sections[kind] = section
    types = sections[1]
    signatures = []
    for _ in range(types.u32()):
        expect(types.byte() == 0x60, "expected function type")
        signatures.append((types.vector(), types.vector()))
    types.done()
    imports = sections[2]
    count = imports.u32()
    for _ in range(count):
        imports.vector()
        imports.vector()
        expect(imports.byte() == 0, "only function imports are supported")
        imports.u32()
    imports.done()
    funcs = sections[3]
    indices = [funcs.u32() for _ in range(funcs.u32())]
    funcs.done()
    expect(rank < len(indices) and indices[rank] < len(signatures), "missing signature")
    signature = signatures[indices[rank]]
    expected = bytes(0x7f if t in (1, 6) else 0x7e for t in capture.parameters)
    expect(signature == (expected, b"\x7f"), "Wasm signature differs from Goose ABI")
    exported = []
    exports = sections[7]
    for _ in range(exports.u32()):
        label, kind, i = exports.vector(), exports.byte(), exports.u32()
        if kind == 0 and i == count + rank:
            exported.append(label.decode())
    exports.done()
    if ir["nodes"][root]["flags"] & 4:
        expect(exported == [name], "expected default export name")
    code = sections[10]
    expect(code.u32() == len(indices), "inconsistent function count")
    for _ in range(rank):
        code.vector()
    body = code.part()
    locals_ = []
    for _ in range(body.u32()):
        num, ty = body.u32(), body.byte()
        expect(ty in (0x7e, 0x7f), "non-integer local")
        locals_.append([num, "i32" if ty == 0x7f else "i64"])
    return body, {"function_index": count + rank, "exports": exported,
                  "parameters": [TYPES[i][0] for i in capture.parameters],
                  "local_groups": locals_, "body_offset": body.base,
                  "instruction_offset": body.base + body.i, "end_offset": body.base + len(body.data)}


PLAIN = {
    0x46: "Eq32", 0x47: "Ne32", 0x49: "Lt32", 0x4b: "Gt32", 0x4d: "Le32", 0x4f: "Ge32",
    0x45: "Eqz32", 0x51: "Eq64", 0x52: "Ne64", 0x54: "Lt64", 0x56: "Gt64",
    0x58: "Le64", 0x5a: "Ge64", 0x71: "And32", 0x7d: "Sub64", 0x88: "Shr64",
}
INDEXED = {0x20: "Get", 0x21: "Set", 0x22: "Tee", 0x0c: "Br", 0x0d: "BrIf"}


def instruction(r, op):
    if op in PLAIN:
        return PLAIN[op] + "{}"
    if op in INDEXED:
        index = r.byte()
        expect(index < 128, "multi-byte local or label index")
        return f"{INDEXED[op]}{{{index}n}}"
    if op in (0x23, 0x24):
        expect(r.byte() == 1, "only the stack pointer global is supported")
        return "ReadSP{}" if op == 0x23 else "WriteSP{}"
    if op == 0x41:
        n = r.byte()
        if n in (0, 1):
            return "True32{}" if n else "False32{}"
        if n < 64 or (192 <= n <= 255 and r.data[r.i:r.i+1] == b"\0"):
            if n >= 192:
                r.byte()
            return f"Small32{{{n & 127}n}}"
        expect(n == 255 and r.byte() == 1, "unsupported i32.const")
        return "Mask32{}"
    if op == 0x42:
        expect(r.byte() == 32, "unsupported i64.const")
        return "Count64{}"
    raise ValueError(f"Wasm capture: unsupported opcode 0x{op:02x} at byte {r.base+r.i-1}")


def sequence(r, stop=0x0b, allow_jump=True):
    ops = []
    while (op := r.byte()) != stop:
        if op == 2:
            expect(r.byte() == 0x40, "expected empty block type")
            ops.append("W.Block{" + sequence(r, allow_jump=allow_jump))
        elif op == 4:
            expect(r.byte() == 0x7f, "expected i32 conditional")
            yes = sequence(r, 5, False)
            no = sequence(r, 11, False)
            ops.append("W.If32{" + yes + ", " + no)
        else:
            expect(allow_jump or op not in (0x0c, 0x0d), "jump inside value conditional")
            ops.append("W.Step{W." + instruction(r, op))
    return "".join(op + ",\n    " for op in ops) + "W.End{}" + "}" * len(ops)


@dataclass
class Target:
    metadata: dict
    instructions: bytes
    code: str

    def module(self, parameters):
        names = [f"p{i}" for i in range(len(parameters))]
        params = [f"{name}: {TYPES[ty][1]}" for name, ty in zip(names, parameters)]
        args = ", ".join(names)
        locals_ = "W.BaseLocals{}"
        for i, t in enumerate(parameters):
            if t == 12:
                names.append(f"ptr{i}")
                params.append(f"ptr{i}: Nat")
                slot = f"W.Packed{{ptr{i}, p{i}}}"
            else:
                slot = {1: "W.Flag", 6: "W.Small"}.get(t, "W.Long") + f"{{p{i}}}"
            locals_ = f"W.SetAt{{{i}n, {slot}, {locals_}}}"
        binder = "".join(f"  for {param}\n" for param in params)
        vals = ", ".join(names)
        wasm = f"W.run(code(), inputs({vals}), m)"
        goose = f"G.eval(C.tree(), C.inputs({args}), S.Modulo{{m}})"
        body = "  {==}"
        booleans = [f"p{i}" for i, t in enumerate(parameters) if t == 1]
        if parameters == [6]:
            # Different short-circuit trees need not reduce to the same
            # symbolic term. Cover the byte domain and the entire Nat tail.
            body = "  match p0:\n"
            body += "".join(f"    case {n}n:\n      {{==}}\n" for n in range(256))
            body += "    case 256n+rest:\n      {==}"
        elif 0 < len(booleans) <= 6:
            # Case splitting is only a proof-search convenience. For larger
            # signatures try conversion directly instead of generating 2^n arms.
            body = "  match " + " ".join(booleans) + ":\n"
            body += "\n".join(f"    case {' '.join(pattern)}:\n      {{==}}"
                              for pattern in product(("True{}", "False{}"), repeat=len(booleans)))
        data = ", ".join(f"{n}n" for n in self.instructions)
        reusable = binder.replace("for ", "for +")
        execution = "execution(" + ", ".join(names + ["m"]) + ")"
        return f"""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Encode.bend as E

def code() -> W.Code:
  {self.code}

def inputs({", ".join(params)}) -> W.Locals:
  {locals_}

law encoding:
  {{E.bytes(code()) == [{data}] : List<&2, Nat>}}

def encoding():
  {{==}}

law execution:
{binder}  for m: Nat
  {{{wasm} == {goose} : S.Value}}

def execution({", ".join(names + ["m"])}):
{body}

law compiled:
{reusable}  for +m: Nat
  for answer: Bool
  for ok: {{Model.run({args}) == Some{{answer}} : Maybe<&2, Bool>}}
  {{S.predicate({wasm}) == Some{{answer}} : Maybe<&2, Bool>}}

def compiled({", ".join(names + ["m", "answer", "ok"])}):
  %Equal.sym(S.Value, {wasm}, {goose}, {execution}) : {{S.predicate(_) == Some{{answer}} : Maybe<&2, Bool>}}
  R.success(C.tree(), C.inputs({args}), m, answer, ok)
"""


def decode(ir, captured, source, stats, module):
    reader, meta = locate(ir, captured, source, stats, module)
    instructions = reader.data[reader.i:]
    code = sequence(reader)
    reader.done()
    return Target(meta, instructions, code)
