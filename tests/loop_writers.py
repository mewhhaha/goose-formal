"""Prove, run and change loops in functions that write a record."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from changes import checked_rows, quoting
from trusted import capture

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "examples/loop_writers"
ROWS = ((3, 0, 1), (4, 0, 1), (3, 0, 0), (5, 0, 1))

# Inputs in the order of the model, the record behind the call, and changes
# of one instruction with the record that the changed code leaves.
CASES = {
    # rows, used, open, seen; end
    "drain": [
        ((ROWS, 4, 5, False, 0), (ROWS, 0, 3, True), [
            ("take two", "42017d2104200210..200437030002400240", "42027d2104200210..200437030002400240", (ROWS, 0, 3, False)),
            ("test another kind", "4103470d00", "4105470d00", (ROWS, 0, 4, True)),
            ("clear the flag", "4101210320", "4100210320", (ROWS, 0, 3, False))]),
        ((ROWS, 4, 1, False, 2), (ROWS, 2, 0, False), [
            ("stop one later", "2001570d01", "2001530d01", (ROWS, 1, 0, True))]),
        ((ROWS, 1, 7, False, 3), (ROWS, 1, 7, False), []),
        (((), 0, 7, True, 0), ((), 0, 7, True), []),
    ],
    # rows, last, seen; kind
    "latest": [
        ((ROWS, 9, False, 3), (ROWS, 2, True), [
            ("skip a row", "42017c21020c", "42037c21020c", (ROWS, 0, True)),
            ("clear the flag", "4101210820", "4100210820", (ROWS, 2, False))]),
        ((ROWS, 9, False, 8), (ROWS, 9, False), []),
        (((), 9, False, 3), ((), 9, False), []),
    ],
    # rows, open, last, seen; kind
    "first": [
        ((ROWS, 5, 9, True, 3), (ROWS, 0, 0, True), [
            ("go on behind the loop", "0c040b", "0c030b", (ROWS, 0, 0, False)),
            ("repeat the round", "0c040b", "0c020b", None),
            ("go on with the loop", "0c040b", "0c000b", (ROWS, 0, 2, False))]),
        ((ROWS, 5, 9, True, 5), (ROWS, 0, 3, True), []),
        ((ROWS, 5, 9, True, 8), (ROWS, 0, 9, False), []),
    ],
    # rows, used, last, seen; kind
    "unwind": [
        ((ROWS, 4, 9, True, 3), (ROWS, 0, 3, True), [
            ("start at six", "42052104", "42062104", (ROWS, 0, 4, True))]),
        ((ROWS, 4, 9, True, 0), (ROWS, 4, 0, False), [
            ("go on behind the return", "0c010b", "0c000b", (ROWS, 0, 5, False))]),
        (((), 0, 9, True, 3), ((), 0, 5, True), []),
    ],
    # rows; kind
    "mark_kind": [
        ((ROWS, 3), (((3, 0, 1), (4, 0, 1), (3, 2, 1), (5, 0, 1)),), [
            ("clear the flag", "4101210820", "4100210820", (((3, 0, 0), (4, 0, 1), (3, 2, 0), (5, 0, 1)),))]),
        ((((4, 6, 0), (3, 9, 0)), 3), (((4, 6, 0), (3, 1, 1)),), [
            ("skip a row", "42017c21020c", "42027c21020c", (((4, 6, 0), (3, 9, 0)),)),
            ("test another kind", "2001470d00", "2001460d00", (((4, 0, 1), (3, 9, 0)),))]),
        (((), 3), ((),), []),
    ],
    # rows, seen; kind
    "shift": [
        (((((3, 7, 1), (4, 8, 0))), False, 9), (((9, 7, 1), (4, 0, 1)), True), [
            ("lose the scalar store", "4101210820", "4100210820", (((9, 7, 1), (4, 0, 1)), False)),
            ("store another number", "4200210520", "4205210520", (((9, 7, 1), (4, 5, 0)), True))]),
        ((((4, 8, 0),), False, 9), (((4, 0, 1),), False), []),
    ],
    # rows, last; kind
    "take": [
        ((((4, 1, 0), (3, 2, 0), (3, 5, 0)), 9, 3), (((4, 1, 0), (3, 2, 1), (3, 5, 0)), 1), [
            ("clear the flag", "4101210820", "4100210820", (((4, 1, 0), (3, 2, 0), (3, 5, 0)), 1))]),
    ],
    # rows, bits; at
    "cover": [
        ((((4, 1, 1), (3, 2, 0), (3, 5, 1)), ((6,), (9,)), 1), (((4, 1, 1), (3, 2, 0), (3, 5, 1)), ((6,), (13,))), [
            ("flip the bits", "86842104", "86852104", (((4, 1, 1), (3, 2, 0), (3, 5, 1)), ((6,), (12,))))]),
    ],
}


def rows(xs):
    return "[" + ", ".join("[" + ", ".join(f"{x}n" for x in row) + "]" for row in xs) + "]"


def show(x):
    return rows(x) if isinstance(x, tuple) else f"{x}{{}}" if isinstance(x, bool) else f"{x}n"


def record(values, ordinals):
    if values is None:
        return "S.Fault{}"
    kinds = {tuple: "table", bool: "bit", int: "word"}
    out = "S.blank()"
    for x, k in reversed(list(zip(values, ordinals))):
        out = f"S.put({k}n, S.{kinds[type(x)]}({show(x)}), {out})"
    return out


def run(folder, receipt):
    """Run the source tree, the model, the compiled code and changed code on whole records."""
    name = receipt["function"]
    text = (folder / "Target.bend").read_text()
    prefix = text[:text.index("law encoding:")]
    program = lambda raw: quote(raw).split("law encoding:")[0].strip()
    inputs = text[text.index("def inputs("):text.index("law linkage:")]
    call = re.search(r"\{(W\.looped\(code\(\), .*) == G\.eval", text[text.index("law execution:"):])[1]
    params = re.findall(r"(p\d+):", inputs.splitlines()[0])
    ordinals = [int(k) for k in re.findall(r"S\.put\((\d+)n", (folder / "Model.bend").read_text().split("def run(")[1])]
    body, quote = quoting(folder, receipt, receipt["wasm"])
    assert prefix.count(program(body)) == 1
    laws, changed = [], []

    def law(left, right):
        laws.append(f"law case{len(laws)}: {{{left} == {right} : S.Value}}\ndef case{len(laws)}(): {{==}}\n")

    for given, after, changes in CASES[name]:
        values = dict(zip(params, map(show, given)), record="4096n", data0="8192n", data1="12288n", m="65536n")
        there = re.sub(r"\b(p\d+|record|data\d|m)\b", lambda x: values[x[1]], call)
        args = ", ".join(map(show, given))
        for left in (f"M.run({args})", f"G.eval(C.tree(), C.inputs({args}), S.Exact{{}})", there):
            law(left, record(after, ordinals))
        for label, old, new, wrong in changes:
            # Two dots stand for the number of a called function.
            found, = re.finditer(old, body.hex())
            assert found.start() % 2 == 0 and len(old) == len(new) and wrong != after, label
            code = "".join(b if b != "." else a for a, b in zip(found[0], new))
            other = body.hex()[:found.start()] + code + body.hex()[found.end():]
            changed.append(program(bytes.fromhex(other)).replace("def code()", f"def changed{len(changed)}()", 1))
            law(there.replace("code()", f"changed{len(changed) - 1}()", 1), record(wrong, ordinals))
    with tempfile.TemporaryDirectory() as tmp:
        for path in folder.glob("*.bend"):
            shutil.copy(path, tmp)
        imports, body = prefix.rsplit("\nimport ", 1)
        line, body = body.split("\n", 1)
        (Path(tmp) / "Cases.bend").write_text("\n\n".join(
            [f"{imports}\nimport {line}\nimport ./Model.bend as M\n", body, *changed, inputs, *laws]))
        result = subprocess.run(["bend", "Cases.bend"], cwd=tmp, capture_output=True, text=True)
        if result.returncode or "ALL PROOFS CHECK" not in result.stdout:
            raise AssertionError(name + ": " + (result.stdout + result.stderr)[:2000])
    print(f"{name}: ran {len(laws)} records, {len(changed)} of them with changed code")


def links(folder):
    """A changed link between the statements of a loop gives another program or none."""
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    for loop in [n for n in nodes.values() if n["kind"] in (28, 29) and nodes[n["right"]]["kind"] == 11]:
        inside = nodes[nodes[loop["right"]]["first"]]
        for node, key, link in ((nodes[loop["right"]], "first", inside["next"]), (loop, "next", loop["id"]),
                                (inside, "next", inside["id"])):
            prior, node[key] = node[key], link
            try:
                other = capture.capture_root(ir, root, general=True)
                assert other.definitions != original.definitions, (loop["id"], key)
            except (ValueError, RecursionError):
                pass
            finally:
                node[key] = prior


def verify():
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", FOLDER / "writers.goose", FOLDER / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    found = json.loads(module.read_bytes())["functions"]
    names = []
    for row in found:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        if receipt["function"] in CASES:
            run(folder, receipt)
            links(folder)
            names.append(receipt["function"])
    assert sorted(names) == sorted(CASES)


def refused(work, compiler):
    """A loop beside a growing table, loops without a table that bounds them, and stores to a row in use."""
    bad = work / "loops.goose"
    bad.write_text("""struct Row { kind: i32, next: i64 }
root struct Stack { rows: Row[>..], used: i64, last: i64 }
fn grows(s: Stack&, n: i64) {
    for i in 0..s.rows.len { if s.rows[i].next == n { s.rows.push(Row { kind: 1, next: n }); } }
}
fn cuts(s: Stack&, n: i64) {
    while s.used > n { s.used -= 1; s.rows.clear(); }
}
fn step(s: Stack&) { s.used -= 1; }
fn calls(s: Stack&, n: i64) {
    while s.used > n { step(s); }
}
fn open(s: Stack&, n: i64) {
    while s.last > n { s.last -= 1; }
}
fn items(s: Stack&, n: i64) {
    for row in s.rows { if row.next == n { s.rows[0].next = 7; } s.last = row.next; }
}
fn counted(s: Stack&, n: i64) {
    for row, i in s.rows { s.rows[i].next = n; s.last = row.next; }
}
fn named(s: Stack&, n: i64) {
    for i in 0..s.rows.len { let row = s.rows[i]; s.rows[i].next = n; s.last = row.next; }
}
fn set(s: Stack&, i: i64, n: i64) { s.rows[i].next = n; }
fn through(s: Stack&, n: i64) {
    for row, i in s.rows { set(s, i, n); s.last = row.next; }
}
""")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad]))
    lookup = capture.Selector(ir)
    for name, why in (("grows", "a table that grows"), ("cuts", "moves through a table"),
                      ("calls", "moves through a table"), ("open", "moves through a table"),
                      ("items", "borrowed"), ("counted", "borrowed"), ("named", "invalid row binding"), ("through", "")):
        try:
            lookup.capture(name, general=True)
        except ValueError as error:
            assert why in str(error), error
        else:
            raise AssertionError(f"accepted {name}")
    print("Refused four loops without a limit, and four stores to a table whose row has a name")


if __name__ == "__main__":
    verify()
