"""Bind the arguments that diagnose passes to diagnose_at to its optimized body.

The callee stays an open assumption, so this check never counts diagnose as
a proved function. Pass a directory containing Module.wasm, Checked.json and
Stats.json for an -O2 library build of the pinned compiler.
"""
from contextlib import contextmanager
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_machine
from changes import elaborate_bodies, reached
from trusted import kernel, reference, wasm
from trusted.layout import Reader, checked_indices, layout

NAMED, INTEGER, NAME, FIELD, BINARY, CALL, INDEX = 38, 12, 17, 21, 19, 20, 22
BLOCK, IF, LET = 11, 27, 10
AND, LESS, GREATER_EQUAL = 52, 39, 42
I32, I64, U16 = 4, 5, 7
RESOLVER = 3069


def expect(ok, message):
    if not ok:
        raise ValueError("diagnose source: " + message)


class Source:
    """Read the two calls and their guard from the checked IR."""

    def __init__(self, ir, root):
        self.nodes, self.types, self.tokens = ir["nodes"], ir["types"], ir["tokens"]
        fn = self.nodes[root]
        expect(self.text(fn) == "diagnose", "wrong function")
        self.params = self.chain(fn["first"])
        expect([self.text(p) for p in self.params] == ["p", "token", "message"]
               and [p["type_id"] for p in self.params[1:]] == [I64, 12], "wrong parameters")
        wrapper, = self.block(fn["right"], 1)
        branch = self.nodes[wrapper["first"]]
        expect(branch["kind"] == IF and branch["next"] == -1, "expected one branch")
        test = self.binary(branch["left"], AND)
        low, high = self.binary(test["left"], GREATER_EQUAL), self.binary(test["right"], LESS)
        self.parameter(low["left"], 1)
        self.zero(low["right"])
        self.parameter(high["left"], 1)
        size = self.nodes[high["right"]]
        expect(size["kind"] == CALL and self.text(size) == "len" and size["type_id"] == I64, "expected the table length")
        self.table = self.tokens_of(size["first"])
        row, sent = self.block(branch["right"], 2)
        expect(row["kind"] == LET, "expected a row snapshot")
        index = self.nodes[row["right"]]
        expect(index["kind"] == INDEX and index["type_id"] == row["type_id"]
               and self.tokens_of(index["left"]) == self.table, "expected a row of the tested table")
        self.parameter(index["right"], 1)
        other, = self.block(branch["third"], 1)
        self.callee, args = self.call(sent)
        fallback, zeros = self.call(other)
        expect(fallback == self.callee, "the branches call different functions")
        self.fields = [self.field(n, row) for n in args]
        for n in zeros:
            self.zero(n["id"])
        self.stride = self.types[row["type_id"]]["size"]

    def text(self, node):
        return self.tokens[node["token"]]["text"]

    def chain(self, i):
        items = []
        while i != -1:
            items.append(self.nodes[i])
            i = items[-1]["next"]
        return items

    def block(self, i, size):
        expect(self.nodes[i]["kind"] == BLOCK, "expected a block")
        items = self.chain(self.nodes[i]["first"])
        expect(len(items) == size, "wrong number of statements")
        return items

    def binary(self, i, op):
        node = self.nodes[i]
        expect(node["kind"] == BINARY and node["integer"] == op and node["type_id"] == 1
               and (op == AND or node["aux"] == I64), "wrong range test")
        return node

    def parameter(self, i, position):
        node, param = self.nodes[i], self.params[position]
        expect(node["kind"] == NAME and node["symbol"] == param["symbol"]
               and node["type_id"] == param["type_id"], f"expected parameter {self.text(param)}")

    def zero(self, i):
        node = self.nodes[i]
        expect(node["kind"] == INTEGER and node["integer"] == 0 and node["type_id"] == I64, "expected zero")

    def tokens_of(self, i):
        """Return the declaration of p.tokens behind the implicit loads."""
        node = self.nodes[self.nodes[i]["left"]]
        expect(node["kind"] == FIELD and self.text(node) == "tokens", "expected the token table")
        self.parameter(self.nodes[node["left"]]["left"], 0)
        return node["symbol"]

    def field(self, node, row):
        base = self.nodes[node["left"]]
        expect(node["kind"] == FIELD and base["kind"] == NAME and base["symbol"] == row["symbol"],
               "expected a field of the snapshot")
        fields = self.chain(self.types[row["type_id"]]["first"])
        for ordinal, decl in enumerate(fields):
            if decl["id"] == node["symbol"]:
                expect(decl["type_id"] == node["type_id"] in (I32, U16), "unexpected field type")
                return ordinal, decl["integer"], decl["type_id"]
        raise ValueError("diagnose source: unknown field")

    def call(self, node):
        expect(node["kind"] == CALL and node["next"] == -1, "expected one final call")
        owner, *args, message = self.chain(node["first"])
        self.parameter(owner["id"], 0)
        self.parameter(message["id"], 2)
        expect(len(args) == 3, "expected three positions")
        return node["symbol"], args

    def program(self, offset, *, with_kind=False):
        # The linked instantiation-note proof checks token.kind as well.
        columns = "W.Column{30n,7n,W.Byte{},W.Unknown{}}" if with_kind else "W.Unknown{}"
        for ordinal, at, ty in sorted(self.fields, reverse=True):
            width = {I32: "Dword", U16: "Unsigned16"}[ty]
            columns = f"W.Column{{{at}n,{ordinal}n,W.{width}{{}},{columns}}}"
        cells = [f"S.cell(row,{i}n)" if ty == U16 else f"B.extend(31n,32n,S.cell(row,{i}n))"
                 for i, _, ty in self.fields]
        return f"""
def tokens() -> Nat:
  {offset}n

def stride() -> Nat:
  {self.stride}n

def columns() -> W.Slot:
  {columns}

# Zero extension for the u16 field, sign extension for the i32 fields.
def fields(+row: List<&2,Nat>) -> List<&2,Nat>:
  [{", ".join(cells)}]

def otherwise() -> List<&2,Nat>:
  [0n,0n,0n]

def source(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Bool.and(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs)))),
    fields(S.row_at(xs,i)),otherwise())
"""


def sections(declaration, linked=False):
    """Split the same instructions before the two calls in either quotation."""
    definitions = {m[1]: proof_machine.parse(m[2]) for m in re.finditer(
        r"^def (code\w*)\((?:last: W\.Code)?\) -> W\.Code:\n((?:  .*\n)+)", declaration, re.M)}
    top = proof_machine.sequence(proof_machine.expand(definitions["code"], definitions))

    def inside(items, i):
        return proof_machine.sequence(items[i][1][0])

    def position(items, name):
        for i, (head, args) in enumerate(items):
            if name == "call":
                if linked and head == "W.Call" and args[1] == "5n":
                    return i
                if not linked and head == "W.Step" and args[0][0] == "W.DeadCall":
                    return i
            elif head == "W.Step" and args[0][0] == "W." + name:
                return i
        raise ValueError(f"missing diagnose {name}")

    at, = [i for i, (head, _) in enumerate(top) if head == "W.Block"]
    arms = inside(inside(top, at), 0)
    hit = inside(arms, 0)
    test, first, second = position(hit, "BrIf"), position(hit, "call"), position(arms, "call")
    pieces = {"frame": top[:at], "guard": hit[:test + 1], "copy": hit[test + 1:first],
              "fallback": arms[1:second], "close": top[at + 1:]}
    target = "A." if linked else ""
    return "".join(f"\ndef {name}() -> W.Code:\n  {proof_machine.body(items, 'W.End{}').replace('Target.', target)}\n"
                   for name, items in pieces.items())


def quote(raw, resolver, program, callee, calls):
    """Quote the body, name its pieces and leave diagnose_at unlinked."""
    def link(i):
        if i == RESOLVER:
            calls.append([i, 2])
            return 2
        # The segmented lookup and the aborts trap in the interpreter. So
        # does diagnose_at. The theorem stops at its operands.
        return None

    body = wasm.Body.read(Reader(raw), link, calls)
    declaration = body.declaration(None)
    text = sections(declaration)
    return f"""import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Encode.bend as E

{resolver.declaration(RESOLVER)}

{declaration}

def invoke(tail: W.Code) -> W.Code:
  W.Step{{W.DeadCall{{{wasm.groups(callee)}}},tail}}
{text}{program}"""


@contextmanager
def altered(node, key, value):
    previous, node[key] = node[key], value
    assert previous != value
    try:
        yield
    finally:
        node[key] = previous


def rejected_sources(ir, root, source):
    nodes = ir["nodes"]
    branch = nodes[nodes[nodes[nodes[root]["right"]]["first"]]["first"]]
    test, hit = nodes[branch["left"]], source.block(branch["right"], 2)
    args = source.chain(hit[1]["first"])
    zeros = source.chain(source.block(branch["third"], 1)[0]["first"])
    token = source.params[1]["symbol"]
    cases = [(test, "integer", 53), (nodes[test["left"]], "integer", 41), (nodes[test["right"]], "integer", 40),
             (nodes[test["right"]], "aux", 9), (branch, "right", branch["third"]),
             (nodes[nodes[hit[0]["right"]]["right"]], "symbol", source.params[0]["symbol"]),
             (nodes[args[1]["left"]], "symbol", token), (args[4], "symbol", token), (args[0], "symbol", token),
             (zeros[2], "integer", 1), (zeros[4], "symbol", token), (hit[1], "symbol", nodes[root]["symbol"])]
    for node, key, value in cases:
        with altered(node, key, value):
            try:
                Source(ir, root)
            except ValueError as error:
                assert str(error).startswith("diagnose source: "), error
            else:
                raise AssertionError(f"accepted changed source at {node['id']}.{key}")
    # Consistent edits describe a different program. The proof rejects them.
    different = {}
    with altered(args[2], "symbol", args[3]["symbol"]):
        different["start read from end"] = Source(ir, root)
    declaration = nodes[args[1]["symbol"]]
    with altered(declaration, "integer", declaration["integer"] + 2):
        different["shifted source field"] = Source(ir, root)
    return len(cases), different


def changes(data, callee):
    """Edit immediates and opcodes, keeping their length and types."""
    resolve = bytes([0x10, RESOLVER & 127 | 128, RESOLVER >> 7])
    call = bytes([0x10, callee & 127 | 128, callee >> 7])

    def at(pattern, count=1, pick=0):
        found = [m.start() for m in re.finditer(re.escape(pattern), data)]
        assert len(found) == count, (pattern.hex(), len(found))
        return found[pick]

    def field(offset, size):
        return at(bytes([0x41, offset, 0x6a, 0x41, size]) + resolve + bytes([0x41, size]) + resolve
                  + {2: b"\x2f\x01\0", 4: b"\x28\x02\0\xac"}[size])

    fallback = at(b"\x20\0" + b"\x42\0" * 3 + b"\x20\x02" + call)
    yield "source field offset", [(field(28, 2) + 1, 30)], "copied"
    yield "start field offset", [(field(8, 4) + 1, 12)], "copied"
    yield "end field offset", [(field(12, 4) + 1, 16)], "copied"
    yield "signed source load", [(at(b"\x2f\x01\0"), 0x2e)], "copied"
    yield "unsigned start", [(field(8, 4) + 16, 0xad)], "copied"
    yield "row stride", [(at(b"\x41\x05\x74") + 1, 4)], "copied"
    yield "copied length", [(at(b"\x41\x20\xfc\x0a\0\0") + 1, 24)], "copied"
    yield "message in the row arm", [(at(b"\x20\x02" + call, 2) + 1, 1)], "copied"
    low, high = at(b"\x20\x01\x42\0\x59") + 4, at(b"\x42\x20\x88\x53") + 3
    yield "inverted sign test", [(low, 0x53)], "tested"
    yield "accepted length", [(high, 0x57)], "tested"
    # Negate both tests and the constant for a skipped one.
    yield "swapped arms", [(low, 0x53), (high, 0x59), (at(b"\x05\x41\0\x0b\x45\x0d") + 2, 1)], "tested"
    for i in range(3):
        yield f"fallback argument {i + 1}", [(fallback + 3 + 2 * i, 1)], "zeros"
    yield "message in the fallback", [(fallback + 9, 1)], "zeros"
    yield "callee in the row arm", [(at(call, 2) + 1, (callee - 1) & 127 | 128)], "split"
    yield "callee in the fallback", [(at(call, 2, 1) + 1, (callee - 1) & 127 | 128)], "split"
    yield "restored frame", [(at(b"\x20\x03\x24\0\x0b") + 1, 5)], "after"


def programs(folder, module):
    """Release the full checked IR before compiling any proof."""
    ir, stats = (json.loads((folder / name).read_bytes()) for name in ("Checked.json", "Stats.json"))
    indices = checked_indices(ir, module, stats)
    root, = [f["id"] for f in stats["function_names"] if f["name"] == "diagnose"]
    source = Source(ir, root)
    declared = next(s for s in ir["symbols"] if s["id"] == source.callee)["node"]
    assert source.text(ir["nodes"][declared]) == "diagnose_at"
    callee = indices[declared]
    offset = ir["nodes"][source.table]["integer"]
    count, different = rejected_sources(ir, root, source)
    alternatives = {name: other.program(offset) for name, other in different.items()}
    return indices[root], callee, source.program(offset), count, alternatives


def reject_variants(work, proof, original, variants):
    """Requote the changes together and check each execution lemma separately."""
    fresh, alternatives = elaborate_bodies(work, [original, *(code for code, _, _ in variants)])
    encoding = "Target_3a_encoding"
    code = "Target_3a_code"
    path = work / "Probe.bendtt"
    for text, label, lemma in variants:
        goal = "DiagnosticCall_3a_" + lemma
        used = reached(proof, [goal])
        needed = used | reached(proof, [encoding])
        pieces = {name for name in needed if name.startswith("Target_3a_")}
        changed = alternatives[text]
        # All definitions besides the requoted target come from the
        # checked proof. Compare the original in this same elaboration.
        for name in pieces:
            assert alternatives[original][name] == proof[name], name
            for dep in reference.TOKEN.findall(changed[name]):
                if dep in fresh:
                    assert fresh[dep] == proof[dep], dep
        assert any(proof[name] != changed[name] for name in pieces & used), label
        if changed[code] != proof[code]:
            assert changed[encoding] != proof[encoding], label
        terms = [changed[name] if name in pieces else term for name, term in proof.items() if name in needed]
        path.write_text("\n\n".join(terms) + "\n")
        result = subprocess.run([kernel.kernel_path(), path], capture_output=True, text=True)
        assert result.returncode == 1 and result.stdout.startswith(
            f"SOME PROOFS FAIL\nIn {goal}:\nexpected: "), (label, result.stdout[:200], result.stderr[:200])


def check(folder):
    raw = (folder / "Module.wasm").read_bytes()
    module = layout(raw)
    index, callee, source, count, different = programs(folder, module)
    _, sig, entry = module.body(index)
    assert sig == (b"\x7f\x7e\x7e", b"") and entry["local_groups"] == [[4, "i32"], [2, "i64"]]
    assert module.body(callee)[1] == (b"\x7f\x7e\x7e\x7e\x7e", b"")
    resolve, abi, child = module.body(RESOLVER)
    assert abi == (b"\x7f\x7f", b"\x7f")
    resolver = wasm.Body.read(resolve, None, [])
    start, end = entry["instruction_offset"], entry["end_offset"]
    data = raw[start:end]
    calls = []
    target = quote(data, resolver, source, callee, calls)
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{a}n,callee{i}()}}" for i, a in calls)
    linkage = f"""
law linkage:
  {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for path in (ROOT / "src").glob("*.bend"):
            shutil.copyfile(path, work / path.name)
        shutil.copyfile(ROOT / "tests/DiagnosticCall.bend", work / "DiagnosticCall.bend")
        (work / "Target.bend").write_text(target + linkage)
        # Keep the module names that the auditors look up.
        (work / "Verify.bend").write_text("import Base\nimport ./DiagnosticCall.bend as D\n")
        subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        kernel.kernel_check(work)
        book = (work / "Proof.bendtt").read_text()
        reference.audit(work, book, target=True, contracts=False)
        kernel.audit_encoding(book, raw, entry)
        kernel.audit_links(book, raw, dict(entry, calls=calls, index_encoding="uleb2",
                                           callees=[dict(child, parameters=["i32", "i32"])]))
        terms = reference.declarations(book)
        assert {"DiagnosticCall_3a_" + name for name in ("split", "passed", "after")} <= terms.keys()

        variants = [(quote(data, resolver, other, callee, []) + linkage, label, "copied")
                    for label, other in different.items()]
        cases = list(changes(data, callee))
        bodies = []
        for label, edits, lemma in cases:
            changed = bytearray(data)
            for position, value in edits:
                assert changed[position] != value, label
                changed[position] = value
            bodies.append([label, list(changed)])
            altered_module = raw[:start] + changed + raw[end:]
            try:
                kernel.audit_encoding(book, altered_module, entry)
            except ValueError as error:
                assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
            else:
                raise AssertionError(f"accepted changed bytes: {label}")
            variants.append((quote(bytes(changed), resolver, source, callee, []) + linkage, label, lemma))

        reject_variants(work, terms, target + linkage, variants)
        print("diagnose: checked both argument lists, rejected", count + len(different), "source changes")
        print("diagnose: rejected", len(cases), "requoted instruction changes")
    subprocess.run(["node", ROOT / "tests/diagnostic_call.mjs", str(callee), str(RESOLVER)], check=True,
                   input=json.dumps([[None, list(data)], *bodies]).encode())


if __name__ == "__main__":
    check(Path(sys.argv[1]))
