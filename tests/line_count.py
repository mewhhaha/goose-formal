"""Bind the line and column loop of two diagnostic writers to its Wasm.

format_token_location and record_diagnostic inline the same source loop. The
theorems in LineCount.bend cover only that loop, so this check counts neither
function as proved. Pass a directory containing Module.wasm, Checked.json and
Stats.json for an -O2 library build of the pinned compiler.
"""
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
from diagnostic_call import RESOLVER, altered
from trusted import kernel, reference, wasm
from trusted.layout import Reader, checked_indices, layout

BLOCK, INTEGER, NAME, DEREFERENCE, BINARY, FIELD, INDEX = 11, 12, 17, 18, 19, 21, 22
IF, FOR, ASSIGN, RANGE = 27, 29, 36, 46
EQUAL, ADD_TO, STORE = 37, 26, 36
U8, I64 = 6, 5
# NodeFlags.F_INCLUSIVE in selfhost/model.goose
INCLUSIVE = 1024
# Local numbers in the order line, column, cursor, limit, saved, header, view.
FUNCTIONS = {"record_diagnostic": (14, 15, 16, 17, 18, 7, 19),
             "format_token_location": (12, 13, 14, 15, 16, 4, 17)}
BOUNDS = {"record_diagnostic": ("origin", "start"), "format_token_location": ("text_start", "start")}
SLOTS = ("line", "column", "cursor", "limit", "saved", "header", "view")


def expect(ok, message):
    if not ok:
        raise ValueError("line count source: " + message)


class Source:
    """Read the loop from the checked IR, with its exact update rule."""

    def __init__(self, ir, root):
        self.nodes, self.tokens = ir["nodes"], ir["tokens"]
        receiver = self.nodes[self.nodes[root]["first"]]
        expect(self.text(receiver) == "p", "wrong receiver")
        self.receiver = receiver["symbol"]
        found = [i for i in self.inside(self.nodes[root]["right"])
                 if self.nodes[i]["kind"] == FOR and self.nodes[self.nodes[i]["left"]]["kind"] == RANGE]
        expect(len(found) == 1, "expected one range loop")
        self.loop = self.nodes[found[0]]
        self.range = self.nodes[self.loop["left"]]
        expect(not self.range["flags"] & INCLUSIVE, "expected an exclusive range")
        bounds = tuple(self.text(self.nodes[self.range[key]]) for key in ("left", "right"))
        expect(bounds == BOUNDS[self.text(self.nodes[root])], "wrong range")
        variable = self.nodes[self.loop["first"]]
        self.cursor = variable["symbol"]
        expect(variable["type_id"] == I64, "expected a word cursor")
        branch, = self.block(self.loop["right"], 1)
        expect(branch["kind"] == IF, "expected one branch")
        self.newline(branch["left"])
        first, reset = self.block(branch["right"], 2)
        other, = self.block(branch["third"], 1)
        line, column = self.update(first, ADD_TO), self.update(reset, STORE)
        expect(self.update(other, ADD_TO) == column and len({line, column, self.cursor}) == 3, "expected two counters")

    def text(self, node):
        return self.tokens[node["token"]]["text"]

    def chain(self, i):
        items = []
        while i != -1:
            items.append(i)
            i = self.nodes[i]["next"]
        return items

    def inside(self, i):
        for item in self.chain(i):
            yield item
            for key in ("left", "right", "third", "first"):
                if self.nodes[item][key] != -1:
                    yield from self.inside(self.nodes[item][key])

    def block(self, i, size):
        expect(self.nodes[i]["kind"] == BLOCK, "expected a block")
        items = [self.nodes[j] for j in self.chain(self.nodes[i]["first"])]
        expect(len(items) == size, "wrong number of statements")
        return items

    def integer(self, i, value, ty):
        node = self.nodes[i]
        expect((node["kind"], node["integer"], node["type_id"]) == (INTEGER, value, ty), f"expected {value}")

    def name(self, i, symbol, ty=I64):
        node = self.nodes[i]
        expect(node["kind"] == NAME and node["symbol"] == symbol and ty in (None, node["type_id"]), "wrong name")

    def newline(self, i):
        """Accept p.text[cursor] == 10 on bytes."""
        test = self.nodes[i]
        expect((test["kind"], test["integer"], test["aux"]) == (BINARY, EQUAL, U8), "expected a byte comparison")
        self.integer(test["right"], 10, U8)
        byte = self.nodes[test["left"]]
        expect(byte["kind"] == INDEX and byte["type_id"] == U8, "expected a byte")
        self.name(byte["right"], self.cursor)
        load = self.nodes[byte["left"]]
        field = self.nodes[load["left"]]
        expect(load["kind"] == DEREFERENCE and field["kind"] == FIELD and self.text(field) == "text", "expected the text")
        self.field = self.nodes[field["symbol"]]
        expect(self.field["integer"] == 0 and self.text(self.field) == "text", "wrong text offset")
        owner = self.nodes[field["left"]]
        expect(owner["kind"] == DEREFERENCE, "expected the program")
        self.name(owner["left"], self.receiver, None)

    def update(self, node, op):
        expect(node["kind"] == ASSIGN and node["integer"] == op, "wrong update")
        self.integer(node["right"], 1, I64)
        target = self.nodes[node["left"]]
        self.name(target["id"], target["symbol"])
        return target["symbol"]


def linker(calls):
    def link(index):
        # The segmented lookup and the aborts trap in the interpreter.
        if index != RESOLVER:
            return None
        calls.append([index, 2])
        return 2
    return link


def header(slots):
    """The first six instructions of the loop, with one-byte operands."""
    cursor, limit, saved = slots[2:5]
    return bytes([0x03, 0x40, 0x20, cursor, 0x20, limit, 0x59, 0x0d, 1, 0x20, cursor, 0x21, saved])


def span(raw, entry, slots):
    """Find the loop body from its Wasm header to its end."""
    data = raw[entry["instruction_offset"]:entry["end_offset"]]
    at, = [m.start() for m in re.finditer(re.escape(header(slots)), data)]
    reader = Reader(data[at + 2:])
    wasm.sequence(reader, linker([]))
    start = entry["instruction_offset"] + at + 2
    return start, start + reader.i


def loops(raw, entry):
    """List the loop bodies in the decoded function."""
    declaration = wasm.Body.read(Reader(raw[entry["instruction_offset"]:entry["end_offset"]]), linker([]), []).declaration(None)
    definitions = {m[1]: proof_machine.parse(m[2]) for m in re.finditer(
        r"^def (code\w*)\((?:last: W\.Code)?\) -> W\.Code:\n((?:  .*\n)+)", declaration, re.M)}
    found, pending = [], [proof_machine.expand(definitions["code"], definitions)]
    while pending:
        term = pending.pop()
        if not isinstance(term, str):
            found.extend([term[2][0]] if term[0] == "W.Loop" else [])
            pending.extend(term[2])
    return found


def quote(data, resolver, slots, calls):
    body = wasm.Body.read(Reader(data), linker(calls), calls)
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{arity}n,callee{i}()}}" for i, arity in calls)
    numbers = dict(zip(SLOTS, slots), kept=slots[4] + 1)
    text = "".join(f"\ndef {name}() -> Nat:\n  {value}n\n" for name, value in numbers.items())
    return body, f"""import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Encode.bend as E

{resolver.declaration(RESOLVER)}

{body.declaration(None)}

def body() -> W.Code:
  code()
{text}
law linkage:
  {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""


def prove(folder, target):
    (folder / "Target.bend").write_text(target)
    return subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], cwd=folder, capture_output=True, text=True)


def rejected_sources(ir, root, source):
    nodes = ir["nodes"]
    branch, = source.block(source.loop["right"], 1)
    test = nodes[branch["left"]]
    first, reset = source.block(branch["right"], 2)
    other, = source.block(branch["third"], 1)
    line = nodes[first["left"]]["symbol"]
    cases = [(test, "integer", 38), (nodes[test["right"]], "integer", 13),
             (nodes[nodes[test["left"]]["right"]], "symbol", line), (first, "integer", 27),
             (nodes[first["right"]], "integer", 2), (nodes[reset["right"]], "integer", 0), (reset, "integer", ADD_TO),
             (nodes[reset["left"]], "symbol", line), (nodes[other["left"]], "symbol", line),
             (branch, "right", branch["third"]), (source.field, "integer", 4),
             (source.range, "flags", source.range["flags"] | INCLUSIVE),
             (source.range, "left", source.range["right"]), (source.range, "right", source.range["left"])]
    for node, key, value in cases:
        with altered(node, key, value):
            try:
                Source(ir, root)
            except ValueError as error:
                assert str(error).startswith("line count source: "), error
            else:
                raise AssertionError(f"accepted changed source at {node['id']}.{key}")
    return len(cases)


def changes(data, slots):
    """Edit immediates and opcodes, keeping their length and types."""
    line, column, cursor, limit, saved, *_ = slots

    def at(pattern):
        found = [m.start() for m in re.finditer(re.escape(bytes(pattern)), data)]
        assert len(found) == 1, (bytes(pattern).hex(), len(found))
        return found[0]

    def bump(slot):
        return at([0x20, slot, 0x42, 1, 0x7c, 0x21, slot])

    yield "limit read as cursor", at([0x20, limit, 0x59]) + 1, cursor
    yield "inclusive limit", at([0x20, limit, 0x59]) + 2, 0x55
    yield "unsigned limit", at([0x20, limit, 0x59]) + 2, 0x5a
    yield "saved cursor", at([0x0d, 1, 0x20, cursor, 0x21, saved]) + 3, limit
    yield "bounds test", at([0x88, 0x5a]) + 1, 0x56
    yield "newline byte", at([0x41, 10, 0x46]) + 1, 13
    yield "inverted byte test", at([0x41, 10, 0x46]) + 2, 0x47
    yield "line step", bump(line) + 3, 2
    yield "line target", bump(line) + 6, column
    yield "column reset", at([0x42, 1, 0x21, column]) + 1, 0
    yield "column step", bump(column) + 3, 0
    yield "column operator", bump(column) + 4, 0x7d
    yield "cursor step", bump(cursor) + 3, 2
    yield "text offset", at([0x28, 2, 0, 0x41, 24]) + 2, 4
    yield "repeated loop", len(data) - 2, 1
    yield "newline exit", at([0x21, column, 0x0c, 1]) + 3, 0


def check(folder):
    raw = (folder / "Module.wasm").read_bytes()
    ir, stats = (json.loads((folder / name).read_bytes()) for name in ("Checked.json", "Stats.json"))
    module = layout(raw)
    indices = checked_indices(ir, module, stats)
    resolve, abi, child = module.body(RESOLVER)
    assert abi == (b"\x7f\x7f", b"\x7f")
    resolver = wasm.Body.read(resolve, None, [])
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for path in (ROOT / "src").glob("*.bend"):
            shutil.copyfile(path, work / path.name)
        shutil.copyfile(ROOT / "tests/LineCount.bend", work / "LineCount.bend")
        # Keep the module names that the auditors look up.
        (work / "Verify.bend").write_text("import Base\nimport ./LineCount.bend as L\n")
        for name, slots in FUNCTIONS.items():
            root, = [f["id"] for f in stats["function_names"] if f["name"] == name]
            source = Source(ir, root)
            entry = module.body(indices[root])[2]
            start, end = span(raw, entry, slots)
            data = raw[start:end]
            calls = []
            body, target = quote(data, resolver, slots, calls)
            assert [proof_machine.show(x) for x in loops(raw, entry)].count(
                proof_machine.show(proof_machine.parse(body.code))) == 1, "loop outside the decoded function"
            run = prove(work, target)
            assert run.returncode == 0, (name, (run.stdout + run.stderr)[-2000:])
            kernel.kernel_check(work)
            book = (work / "Proof.bendtt").read_text()
            reference.audit(work, book, target=True, contracts=False)
            kernel.audit_encoding(book, raw, {"instruction_offset": start, "end_offset": end})
            kernel.audit_links(book, raw, dict(entry, calls=calls, index_encoding="uleb2",
                                               callees=[dict(child, parameters=["i32", "i32"])]))
            assert {"LineCount_3a_" + law for law in ("enters", "counted")} <= reference.declarations(book).keys()
            count = rejected_sources(ir, root, source)

            # The other loop differs only in its local numbers and abort sites.
            cases = list(changes(data, slots)) if name == "record_diagnostic" else []
            for label, position, value in cases:
                assert data[position] != value, label
                changed = bytearray(data)
                changed[position] = value
                run = prove(work, quote(bytes(changed), resolver, slots, [])[1])
                assert run.returncode and "Location: turn\n" in run.stdout + run.stderr, (
                    label, (run.stdout + run.stderr)[-2000:])
            print(f"{name}: checked the line and column loop, rejected", count, "source and", len(cases),
                  "instruction changes")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
