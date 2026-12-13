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


def locate(ir, function, source, stats, module):
    """Match the order of ordinary functions in goosew's cg_collect."""
    root = function["root"]
    ordinary = {}
    for entry in stats["function_names"]:
        index = entry["id"]
        if index <= root:
            n = ir["nodes"][index]
            if n["kind"] in (3, 43) and n["flags"] & (8 | 128 | 256) == 256:
                ordinary[index] = entry
    name = function["function"]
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
    reference = function["reference"]
    ref_id = reference["id"] if reference else None
    if reference:
        layout = ir["types"][reference["element"]]
        fields = [ir["nodes"][i] for i in reference["fields"]]
        expect(ir["pointer_bytes"] == 4 and ir["types"][ref_id]["size"] == 4
               and layout["size"] == 16 and [f["integer"] for f in fields] == [0, 8]
               and all(ir["types"][f["type_id"]]["size"] == 8 for f in fields),
               "unsupported Wasm32 cursor layout")

    def abi(types):
        return bytes(0x7f if t in (1, 2, 6, ref_id) else 0x7e for t in types)

    expect(signature == (abi(function["params"]), abi(function["results"])),
           "Wasm signature differs from Goose ABI")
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
    return body, {"function_index": count + rank, "exports": exported, "name": name,
                  "results": [TYPES[i][0] for i in function["results"]],
                  "parameters": [reference["name"] if i == ref_id else TYPES[i][0]
                                 for i in function["params"]],
                  "local_groups": locals_, "body_offset": body.base,
                  "instruction_offset": body.base + body.i, "end_offset": body.base + len(body.data)}


PLAIN = {
    0x1a: "Drop", 0x7c: "Add64",
    0xad: "Extend32", 0x86: "Shl64", 0x84: "Or64", 0x72: "Or32",
    0x6a: "Add32", 0xa7: "Wrap64", 0xc0: "Extend8",
    0x46: "Eq32", 0x47: "Ne32", 0x49: "Lt32", 0x4b: "Gt32", 0x4d: "Le32", 0x4f: "Ge32",
    0x45: "Eqz32", 0x51: "Eq64", 0x52: "Ne64", 0x54: "Lt64", 0x56: "Gt64",
    0x53: "LtS64", 0x55: "GtS64", 0x57: "LeS64",
    0x58: "Le64", 0x59: "GeS64", 0x5a: "Ge64", 0x71: "And32", 0x7d: "Sub64", 0x88: "Shr64",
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
        n = r.byte()
        if n >= 64:
            expect(192 <= n <= 255 and r.byte() == 0, "unsupported i64.const")
            n -= 128
        return "Count64{}" if n == 32 else f"Const64{{{n}n}}"
    if op in (0x29, 0x37):
        expect(r.u32() == 3 and r.u32() == 0, "expected aligned word operation with zero offset")
        return "Load64{}" if op == 0x29 else "Store64{}"
    if op == 0x2d:
        expect(r.u32() == 0 and r.u32() == 0, "expected byte load with zero offset")
        return "Load8{}"
    raise ValueError(f"Wasm capture: unsupported opcode 0x{op:02x} at byte {r.base+r.i-1}")


def sequence(r, call, stop=0x0b, local_depth=None):
    # In a value conditional, branches may target nested void blocks
    # without crossing the value-producing label.
    inner = None if local_depth is None else local_depth + 1
    ops = []
    while (op := r.byte()) != stop:
        if op in (2, 3):
            expect(r.byte() == 0x40, "expected empty block type")
            label = "Block" if op == 2 else "Loop"
            ops.append("W." + label + "{" + sequence(r, call, local_depth=inner))
        elif op == 4:
            kind = r.byte()
            if kind == 0x40:
                ops.append("W.IfVoid{" + sequence(r, call, local_depth=inner))
            else:
                expect(kind == 0x7f, "expected i32 conditional")
                yes = sequence(r, call, 5, 0)
                no = sequence(r, call, 11, 0)
                ops.append("W.If32{" + yes + ", " + no)
        elif op == 0x10:
            index = r.u32()
            expect(index <= 255, "unsupported function index")
            if r.data[r.i:r.i+1] == b"\0":
                # Emitted failure handler followed by unreachable. Its
                # execution is a fault, so success requires skipping it.
                r.byte()
                ops.append(f"W.Step{{W.Abort{{{index}n}}")
            else:
                arity = call(index)
                ops.append(f"W.Call{{{index}n, {arity}n, callee{index}()")
        else:
            if local_depth is not None and op in (0x0c, 0x0d):
                expect(r.i < len(r.data) and r.data[r.i] < local_depth, "branch exits value conditional")
            ops.append("W.Step{W." + instruction(r, op))
    return "".join(op + ",\n    " for op in ops) + "W.End{}" + "}" * len(ops)


@dataclass
class Body:
    instructions: bytes
    code: str
    calls: list

    def declaration(self, index):
        suffix = str(index) if index is not None else ""
        label = "callee" + suffix if suffix else "code"
        data = ", ".join(f"{n}n" for n in self.instructions)
        return f"""def {label}() -> W.Code:
  {self.code}

law encoding{suffix}:
  {{E.bytes({label}()) == [{data}] : List<&2, Nat>}}

def encoding{suffix}():
  {{==}}"""


@dataclass
class Target:
    metadata: dict
    bodies: dict

    def modules(self, capture, manual=False):
        parameters = capture.parameters
        memory_import = "import ./Memory.bend as Memory\n" if capture.memory else ""
        names = [f"p{i}" for i in range(len(parameters))]
        params = [f"{name}: {capture.param_type(ty)}" for name, ty in zip(names, parameters)]
        args = ", ".join(names)
        locals_ = "W.BaseLocals{}"
        for i, t in enumerate(parameters):
            if capture.reference and i == 1:
                continue
            if t == 12:
                names.append(f"ptr{i}")
                params.append(f"ptr{i}: Nat")
                if capture.memory:
                    params[i] = "+" + params[i]
                    slot = f"W.Packed{{ptr{i}, S.count(p{i}), p{i}}}"
                else:
                    slot = f"W.Packed{{ptr{i}, p{i}, Nil{{}}}}"
            else:
                slot = {1: "W.Flag", 2: "W.Signed8", 6: "W.Small"}.get(t, "W.Long") + f"{{p{i}}}"
            if capture.reference and i == 0:
                slot = "W.Ref{record, ptr0, p0, p1}"
            index = i - int(bool(capture.reference) and i > 0)
            locals_ = f"W.SetAt{{{index}n, {slot}, {locals_}}}"
        if capture.reference:
            names.append("record")
            params.append("record: Nat")
        binder = "".join(f"  for {param.lstrip('+')}\n" for param in params)
        vals = ", ".join(names)
        wasm = f"W.run(code(), inputs({vals}), m)"
        goose = f"G.eval(C.tree(), C.inputs({args}), S.Modulo{{m}})"
        body = "  {==}"
        booleans = [f"p{i}" for i, t in enumerate(parameters) if t == 1]
        if parameters == [12, 5] and capture.memory and not capture.reference:
            body = """  match p0 p1:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+i:
      {==}
    case h <> Nil{} 0n:
      {==}
    case h <> v <> t 0n:
      {==}
    case h <> t 1n+i:
      execution(t, i, ptr0, m)"""
        elif parameters in ([6], [5], [9]):
            # Different short-circuit trees need not reduce to the same
            # symbolic term. Split at small literals, then check one
            # universal case for the entire tail, including negative i64s.
            count = 256 if parameters == [6] else 1 + max(
                (n["integer"] for n in capture.evidence["nodes"]
                 if n["kind"] == 12 and 0 <= n["integer"] < 128), default=0)
            body = "  match p0:\n"
            body += "".join(f"    case {n}n:\n      {{==}}\n" for n in range(count))
            body += f"    case {count}n+rest:\n      {{==}}"
        elif 0 < len(booleans) <= 6:
            # Case splitting is only a proof-search convenience. For larger
            # signatures try conversion directly instead of generating 2^n arms.
            body = "  match " + " ".join(booleans) + ":\n"
            body += "\n".join(f"    case {' '.join(pattern)}:\n      {{==}}"
                              for pattern in product(("True{}", "False{}"), repeat=len(booleans)))
        main = self.metadata["function_index"]
        definitions = "\n\n".join(b.declaration(None if i == main else i) for i, b in self.bodies.items())
        links = ", ".join(f"E.Link{{{i}n, {arity}n, callee{i}()}}" for i, arity in self.metadata["calls"])
        result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
        payload = "Bool" if capture.predicate else "S.Atom"
        success = "Some{answer}" if capture.predicate else "S.Good{answer}"
        lemma = "success" if capture.predicate else "returned"
        observed = f"S.predicate({wasm})" if capture.predicate else wasm
        hole = "S.predicate(_)" if capture.predicate else "_"
        reusable = binder.replace("for ", "for +")
        arguments = ", ".join(names + ["m"])
        implementation = "" if manual else f"def execution({arguments}):\n{body}\n"
        prefix = "Target." if manual else ""
        invocation = f"W.run({prefix}code(), {prefix}inputs({vals}), m)"
        finish = f"""def {prefix}compiled({arguments}, answer, ok):
  %Equal.sym(S.Value, {invocation}, {goose}, {prefix}execution({arguments})) : {{{hole} == {success} : {result}}}
  R.{lemma}(C.tree(), C.inputs({args}), m, answer, ok)
"""
        program = f"""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Encode.bend as E
{memory_import}
{definitions}

def inputs({", ".join(params)}) -> W.Locals:
  {locals_}

law linkage:
  {{E.calls(code()) == [{links}] : List<&2, E.Binding>}}

def linkage():
  {{==}}

law execution:
{binder}  for m: Nat
  {{{wasm} == {goose} : S.Value}}

{implementation}
law compiled:
{reusable}  for +m: Nat
  for answer: {payload}
  for ok: {{Model.run({args}) == {success} : {result}}}
  {{{observed} == {success} : {result}}}

"""
        return (program, finish) if manual else (program + finish, "")


def decode(ir, captured, source, stats, module):
    expect(captured.results in ([1], [5], [9], [6, 1], [2, 1], [12, 1]), "unsupported result signature")
    if 12 in captured.results:
        expect(captured.parameters.count(12) == 1, "returned view needs exactly one input buffer")
    functions = captured.evidence["functions"]
    reached = {e["id"] for e in stats["function_names"]}
    located = {}
    for fn in functions:
        if fn["index"] and fn["root"] not in reached:
            continue
        path = Path(ir["sources"][fn["source"]]).resolve()
        reader, meta = locate(ir, fn, path if fn["index"] else source, stats, module)
        index = meta["function_index"]
        expect(index not in located, "two declarations mapped to the same body")
        located[index] = reader, meta
    main = next(iter(located))
    bodies = {}
    active = set()

    def visit(i):
        expect(i in located and i not in active, f"unresolved or recursive call to function {i}")
        if i not in bodies:
            active.add(i)
            reader, _ = located[i]
            instructions = reader.data[reader.i:]
            calls = []

            def call(j):
                arity = visit(j)
                calls.append([j, arity])
                calls.extend(bodies[j].calls)
                return arity

            code = sequence(reader, call)
            reader.done()
            bodies[i] = Body(instructions, code, calls)
            active.remove(i)
        return len(located[i][1]["parameters"])

    visit(main)
    meta = located[main][1]
    meta["memory"] = captured.memory
    if captured.reference:
        meta["record"] = {"bytes": 16, "slice_offset": 0, "position_offset": 8}
    meta["callees"] = [located[i][1] for i in bodies if i != main]
    meta["calls"] = bodies[main].calls
    return Target(meta, bodies)
