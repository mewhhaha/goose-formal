"""Prove, run and change loops in functions that write a record."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from changes import checked_rows, quoting
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "examples/loop_writers"
ROWS = ((3, 0, 1), (4, 0, 1), (3, 0, 0), (5, 0, 1))
GUARDS = ((1, 10, 0), (2, 20, 1), (3, 30, 0), (4, 40, 1))
NUMBERS = ((3,), (5,), (3,), (7,))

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
    # nums, nlen; x
    "drop": [
        ((NUMBERS, 4, 3), (((7,), (5,), (3,), (7,)), 2), [
            ("take two", "42017d2103", "42027d2103", (NUMBERS, 0)),
            ("keep the others", "2001520d00", "2001510d00", (((3,), (3,), (3,), (7,)), 2))]),
        ((NUMBERS, 3, 8), (NUMBERS, 3), []),
        (((), 0, 3), ((), 0), []),
    ],
    # guards, glen
    "kill": [
        ((GUARDS, 4), ((GUARDS[0], GUARDS[2], GUARDS[2], GUARDS[3]), 2), [
            ("skip a row", "42017c2101", "42027c2101", (GUARDS, 4)),
            ("copy the other way", "200420054111fc0a", "200520044111fc0a", ((GUARDS[0], *GUARDS[1:2] * 3), 1)),
            ("copy a part of the row", "200420054111fc0a", "200420054110fc0a", None),
            ("copy beyond the row", "200420054111fc0a", "200420054112fc0a", None)]),
        ((GUARDS, 1), (GUARDS, 1), []),
    ],
    # guards, nums, glen, nlen; x
    "purge": [
        ((((3, 1, 0), (4, 2, 1)), ((3,), (3,), (8,)), 2, 3, 3), (((4, 2, 1), (4, 2, 1)), ((8,), (3,), (8,)), 1, 1), [
            ("leave behind the first loop", "590d0102400240200010..280200", "590d0202400240200010..280200",
             (((4, 2, 1), (4, 2, 1)), ((3,), (3,), (8,)), 1, 3))]),
    ],
    # guards, nums, glen, nlen; x
    "tidy": [
        ((GUARDS, ((3,), (8,), (3,)), 4, 3, 3), ((GUARDS[0], GUARDS[2], GUARDS[2], GUARDS[3]), ((8,), (8,), (3,)), 2, 1), [
            ("skip a row in the called function", "200242017c21020b0c000b0b0c000b", "200242027c21020b0c000b0b0c000b",
             (GUARDS, ((8,), (8,), (3,)), 4, 1))]),
    ],
    # rows, ids
    "number_rows": [
        ((((3, 7, 0), (4, 8, 1)), ((1,), (0,), (5,))), (((3, 1, 0), (4, 0, 1)),), [
            ("skip a row", "42017c2102", "42027c2102", (((3, 7, 0), (4, 0, 1)),))]),
        ((((3, 7, 0), (4, 8, 1)), ((1,), (0,))), (((3, 1, 0), (4, 0, 1)),), [
            ("test for a missing row", "422088590d00", "422088570d00", (((3, 7, 0), (4, 8, 1)),))]),
        (((), ((3,),)), ((),), []),
    ],
    # ids, base, rows
    "mark_rows": [
        ((((4,), (6,), (4,)), 4, ((3, 1, 0), (3, 2, 0))), (((3, 1, 1), (3, 2, 0)),), [
            ("clear the flag", "41012108", "41002108", (((3, 1, 0), (3, 2, 0)),)),
            ("test another number", "290300520d00", "290300510d00", (((3, 1, 0), (3, 2, 1)),))]),
        (((), 4, ROWS), (ROWS,), []),
    ],
    # rows; kind. The answer stands before the record.
    "mark_last": [
        ((ROWS, 3), (2, (*ROWS[:2], (3, 0, 1), ROWS[3])), [
            ("clear the flag", "4101210a", "4100210a", (2, ((3, 0, 0), *ROWS[1:]))),
            ("skip rows", "42017c2104", "42037c2104", (0, ROWS)),
            ("return the end", "200621030b0b", "200521030b0b", (4, (*ROWS[:2], (3, 0, 1), ROWS[3])))]),
        ((ROWS, 8), (-1, ROWS), []),
        (((), 3), (-1, ()), []),
    ],
    # rows, last; kind
    "mark_first": [
        ((ROWS, 9, 3), (True, ((3, 0, 1), (4, 1, 1), (3, 0, 0), (5, 0, 1)), 2), [
            ("return another answer", "410121020c04", "410021020c04",
             (False, ((3, 0, 1), (4, 1, 1), (3, 0, 0), (5, 0, 1)), 2)),
            ("go on with the loop", "410121020c04", "410121020c00",
             (False, ((3, 0, 1), (4, 1, 1), (3, 2, 0), (5, 3, 1)), 2))]),
        ((ROWS, 9, 8), (False, ((3, 0, 1), (4, 1, 1), (3, 2, 0), (5, 3, 1)), 9), []),
        (((), 9, 3), (False, (), 9), []),
    ],
}


def rows(xs):
    return "[" + ", ".join("[" + ", ".join(f"{x}n" for x in row) + "]" for row in xs) + "]"


def show(x):
    return rows(x) if isinstance(x, tuple) else f"{x}{{}}" if isinstance(x, bool) else f"{x}n"


def value(x):
    if x == -1:
        return "S.boundary(True{}, 0n)"
    return f"S.{ {tuple: 'table', bool: 'bit', int: 'word'}[type(x)]}({show(x)})"


def record(values, ordinals, results):
    """The written record behind a call, with the answer before it if there is one."""
    if values is None:
        return "S.Fault{}"
    fields = values[len(results):]
    assert len(fields) == len(ordinals)
    out = "S.blank()"
    for x, k in reversed(list(zip(fields, ordinals))):
        out = f"S.put({k}n, {value(x)}, {out})"
    return f"S.apply(~S.pair, {value(values[0])}, {out})" if results else out


def run(folder, receipt):
    """Run the source tree, the model, the compiled code and changed code on whole records."""
    name = receipt["function"]
    text = (folder / "Target.bend").read_text()
    prefix = text[:text.index("law encoding:")]
    program = lambda raw: quote(raw).split("law encoding:")[0].strip()
    inputs = text[text.index("def inputs("):text.index("law linkage:")]
    call = re.search(r"\{(W\.looped(?:_answer)?\(code\(\), .*) == G\.eval", text[text.index("law execution:"):])[1]
    params = re.findall(r"(p\d+):", inputs.splitlines()[0])
    projected, results = receipt["signature"]["projected"], receipt["signature"]["results"]
    written, = [r for r in (projected, *projected.get("others", [])) if not capture.read_only(r)]
    ordinals = [f["ordinal"] for f in written["observed"]]
    body, quote = quoting(folder, receipt, receipt["wasm"])
    assert prefix.count(program(body)) == 1
    laws, changed = [], []

    def law(left, right):
        laws.append(f"law case{len(laws)}: {{{left} == {right} : S.Value}}\ndef case{len(laws)}(): {{==}}\n")

    for given, after, changes in CASES[name]:
        values = dict(zip(params, map(show, given)), record="4096n", record1="4608n", m="65536n",
                      data0="8192n", data1="12288n", data2="16384n",
                      header0="5120n", header1="6144n")
        there = re.sub(r"\b(p\d+|record1?|data\d|header\d|m)\b", lambda x: values[x[1]], call)
        args = ", ".join(map(show, given))
        for left in (f"M.run({args})", f"G.eval(C.tree(), C.inputs({args}), S.Exact{{}})", there):
            law(left, record(after, ordinals, results))
        for label, old, new, wrong in changes:
            # Two dots stand for the number of a called function.
            found, = re.finditer(old, body.hex())
            assert found.start() % 2 == 0 and len(old) == len(new) and wrong != after, label
            code = "".join(b if b != "." else a for a, b in zip(found[0], new))
            other = body.hex()[:found.start()] + code + body.hex()[found.end():]
            changed.append(program(bytes.fromhex(other)).replace("def code()", f"def changed{len(changed)}()", 1))
            law(there.replace("code()", f"changed{len(changed) - 1}()", 1), record(wrong, ordinals, results))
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


def forged_copies(folder, receipt):
    """The replay refuses evidence whose row store is not the copy that the program has."""
    saved = {name: (folder / name).read_text() for name in ("capture.json", "CheckedRows.json")}
    nodes = {n["id"]: n for n in json.loads(saved["capture.json"])["nodes"]}
    copies = [n for n in nodes.values() if n["kind"] == 36 and n["right"] >= 0
              and nodes[n["left"]]["kind"] == nodes[n["right"]]["kind"] == 22]

    layout = {"capture.json": {"indent": 2}, "CheckedRows.json": {"separators": (",", ":")}}

    def write(name, rows):
        return json.dumps(rows, **layout[name]) + "\n"

    def audit():
        kernel.audit(folder, receipt["wasm"], receipt["signature"], receipt["function"], receipt.get("contracts"),
                     partial=receipt.get("partial", False))

    def refuse(label, alone, changes, extra=None):
        """Change nodes in the evidence and in the checked rows. `alone` says that the audit needs no second capture."""
        try:
            for name, text in saved.items():
                changed = json.loads(text)
                for n in changed["nodes"]:
                    n.update(changes.get(n["id"], {}))
                changed["nodes"] += [extra] if extra else []
                (folder / name).write_text(write(name, changed))
            for check in [audit] if alone else [audit, lambda: capture.replay_rows(folder)]:
                try:
                    check()
                except (ValueError, KeyError):  # a link to no node stops the audit too
                    return
            raise AssertionError(f"accepted a row store with {label}")
        finally:
            for name, text in saved.items():
                (folder / name).write_text(text)

    # Only the changed nodes may differ, not the way the file is written.
    assert all(write(name, json.loads(text)) == text for name, text in saved.items())
    audit()
    capture.replay_rows(folder)
    count = 0
    for store in copies:
        row, item = nodes[store["left"]], nodes[store["right"]]
        table = nodes[item["left"]]
        field = nodes[table["left"]] if table["kind"] == 18 else table
        others = {n["symbol"] for n in nodes.values() if n["kind"] == 21 and n["type_id"] == field["type_id"]} - {field["symbol"]}
        forged = [
            ("another operator", True, {store["id"]: {"integer": 26}}),
            ("an operator function", True, {store["id"]: {"symbol": 0}}),
            ("a slice on the left", True, {row["id"]: {"third": row["right"]}}),
            ("the other row on the right", False, {item["id"]: {"right": row["right"]}}),
            ("both rows swapped", False, {store["id"]: {"left": item["id"], "right": row["id"]}}),
            ("a number on the right", False, {store["id"]: {"right": item["right"]}}),
            ("a slice on the right", False, {item["id"]: {"third": item["right"]}}),
            ("another table", False, {field["id"]: {"symbol": next(iter(others), -5)}}),
            ("a table of another record", False, {field["id"]: {"left": item["right"]}}),
        ]
        if row["type_id"] not in kernel.TYPES:
            forged += [
                ("the table on the right", True, {store["id"]: {"right": table["id"]}}),
                ("a row of another type", True, {item["id"]: {"type_id": 1000}}),
                ("a row of a number", True, {item["id"]: {"left": item["right"]}}),
                ("a converted row on the left", True, {row["id"]: {"coerced_type": item["type_id"]}}),
                ("a captured row on the left", True, {row["id"]: {"captures": 0}}),
            ]
        for case in forged:
            refuse(*case)
        refuse("a second one beside it", False, {}, store | {"id": max(nodes) + 1})
        count += len(forged) + 1
    if copies:
        print(f"{receipt['function']}: refused {count} forged copies of a row")


def verify(source="writers", plan="plan", others=("reset",), partial=False):
    # The check of calls takes no partial proofs.
    checks = [] if partial else ["--check-calls"]
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", FOLDER / f"{source}.goose", FOLDER / f"{plan}.json", "--wasm", "-O2",
         "--complete", *checks], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", *checks], check=True)
    found = json.loads(module.read_bytes())["functions"]
    names = []
    for row in found:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        if receipt["function"] in CASES:
            run(folder, receipt)
            links(folder)
            forged_copies(folder, receipt)
            names.append(receipt["function"])
    planned = {entry["function"] for entry in json.loads((FOLDER / f"{plan}.json").read_text())}
    assert sorted(names) == sorted(planned - set(others))


def swaps():
    verify("swaps", "swaps-plan", ())


def beside():
    """Loops that read another record, and loops whose function returns a number too."""
    verify("beside", "beside-plan", (), partial=True)


def refused(work, compiler):
    """A loop beside a growing table, loops without a limit, stores to a row in use, and copies between two tables."""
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
struct Pair { rows: Row[>..]&, spare: Row[>..]&, nums: i64[>..]&, used: i64 }
fn find(p: Pair&, n: i64) -> i64 {
    var i = 0;
    while i < p.rows.len { if p.rows[i].next == n { return i; } i++; }
    return -1;
}
fn after(p: Pair&, i: i64, j: i64) { if find(p, i) > 0 { p.rows[i] = p.rows[j]; p.used = 1; } }
fn before(p: Pair&, i: i64, j: i64) { p.rows[i] = p.rows[j]; if find(p, i) > 0 { p.used = 1; } }
fn number(p: Pair&, i: i64, j: i64) { if find(p, i) > 0 { p.nums[i] = p.nums[j]; p.used = 1; } }
root struct Names { ids: i64[>..], base: i64 }
fn both(s: Stack&, m: Names&) {
    for i in 0..m.ids.len { if i < s.rows.len { s.rows[i].next = m.ids[i]; m.ids[i] = 0; } }
}
fn same(s: Stack&, t: const Stack&) {
    for i in 0..t.rows.len { if i < s.rows.len { s.rows[i].next = t.rows[i].next; } }
}
fn longer(s: Stack&, m: Names&) {
    for i in 0..s.rows.len { m.ids.push(i); s.rows[i].next = i; }
}
fn reached(s: Stack&, n: i64) -> i64 {
    for i in 0..s.rows.len { let row: const Row& = s.rows[i]; s.rows[i].next = n; if row.next == n { return i; } }
    return -1;
}
fn two(s: Stack&, n: i64) -> i64, bool {
    for i in 0..s.rows.len { if s.rows[i].next == n { s.last = i; return i, true; } }
    return 0, false;
}
fn swaps(p: Pair&) {
    var i = 0;
    while i < p.used {
        if p.rows[i].next == 0 { p.used--; p.rows[i] = p.spare[p.used]; } else { i++; }
    }
}
""")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad]))
    lookup = capture.Selector(ir)
    assert lookup.capture("find", general=True)
    for name, why in (("grows", "a table that grows"), ("cuts", "moves through a table"),
                      ("calls", "moves through a table"), ("open", "moves through a table"),
                      ("items", "borrowed"), ("counted", "borrowed"), ("named", "invalid row binding"), ("through", ""),
                      ("swaps", "expected a row of the same exclusive table"),
                      ("both", "a branch over several records"), ("same", "a unique table"),
                      ("longer", "several records"), ("reached", "borrowed"), ("two", "several results"),
                      ("after", ""), ("before", ""), ("number", "")):
        try:
            lookup.capture(name, general=True)
        except ValueError as error:
            assert why in str(error), error
        else:
            raise AssertionError(f"accepted {name}")
    print("Refused four loops without a limit, five stores to a table whose row has a name, writes to two records, "
          "a second record of the same type, two results, a copy from another table, and copies without a loop")


if __name__ == "__main__":
    verify()
    swaps()
    beside()
