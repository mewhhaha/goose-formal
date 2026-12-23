"""Check that every search is bounded by the table that it reads."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """struct Row { kind: i64, link: i32 }
struct Item { kind: i64, link: i32, extra: i64 }
root struct Tree { rows: Row[>..], extra: i64[>..] }
root struct Pool { items: Item[>..], rows: Row[>..] }
root struct Log { count: i64, items: Item[>..] }
struct Out { found: i64, extra: i64 }

fn rows(t: const Tree&, start: i64) -> i64 {
    var cur = start;
    while cur >= 0 && t.rows[cur].kind == 18 { cur = t.rows[cur].link; }
    return cur;
}
fn items(p: const Pool&, start: i64) -> i64 {
    var cur = start;
    while cur >= 0 && p.items[cur].kind == 18 { cur = p.items[cur].link; }
    return cur;
}
fn others(p: const Pool&, start: i64) -> i64 {
    var cur = start;
    while cur >= 0 && p.rows[cur].kind == 18 { cur = p.rows[cur].link; }
    return cur;
}
// Test one table and follow the links of another.
fn gated(p: const Pool&, start: i64, key: i64) -> i64 {
    var cur = start;
    while cur >= 0 && p.items[key].kind == p.rows[cur].kind { cur = p.rows[cur].link; }
    return cur;
}
// Copy each row before it is compared.
fn copied(l: const Log&, kind: i64) -> i64 {
    for item in l.items { if item.kind == kind { return item.extra; } }
    return -1;
}

fn once(a: const Tree&, start: i64) -> i64 { return rows(a, rows(a, start)); }
fn records(a: const Tree&, b: const Tree&, start: i64) -> i64 { return rows(b, rows(a, start)); }
fn swapped(a: const Tree&, b: const Tree&, start: i64) -> i64 { return rows(a, rows(b, start)); }
fn types(a: const Tree&, p: const Pool&, start: i64) -> i64 { return items(p, rows(a, start)); }
fn fields(p: const Pool&, start: i64) -> i64 { return others(p, items(p, start)); }
fn nested(a: const Tree&, b: const Tree&, start: i64) -> i64 { return records(b, a, start); }
fn tested(p: const Pool&, start: i64, key: i64) -> i64 { return gated(p, items(p, start), key); }
fn copies(a: const Tree&, l: const Log&, start: i64) -> i64 { return copied(l, rows(a, start)); }
fn publish(a: const Tree&, b: const Tree&, out: Out&, start: i64) -> bool {
    let x = rows(a, start);
    let y = rows(b, x);
    if y < 0 { out.found = -1; return false; }
    out.found = y;
    return true;
}
fn writes(a: const Tree&, b: const Tree&, out: Out&, start: i64) { out.found = rows(b, rows(a, start)); }
"""
# Each bound is an argument slot and a table field of its record. An outer
# call comes before the calls in its arguments.
WALKS = {
    "once": ([0, 0], None),
    "records": ([1, 0], [[1, 0], [0, 0]]),
    "swapped": ([0, 0], [[0, 0], [1, 0]]),
    "types": ([1, 0], [[1, 0], [0, 0]]),
    "fields": ([0, 1], [[0, 1], [0, 0]]),
    "nested": ([1, 0], [[1, 0], [0, 0]]),
    "tested": ([0, 1], [[0, 1], [0, 0]]),
    "copies": ([1, 1], [[1, 1], [0, 0]]),
}
UNSUPPORTED = {"writes": "table access in an update", "publish": "several table walks need a read-only query"}


def chain(n, *extra):
    """Every row links to the next. The last row has another kind."""
    return [[18, i + 1, *extra] if i < n - 1 else [17, 0, *extra] for i in range(n)]


# Run each search past the end of the other table and past ten visits.
RUNS = {
    "once": [([chain(20), 0], 19)],
    "records": [([chain(3), chain(20), 0], 19), ([chain(20), chain(3), 0], None), ([chain(20), chain(20), 19], 19)],
    "types": [([chain(3), chain(20), 0], 19), ([chain(20), chain(3), 17], None)],
    "fields": [([chain(3), chain(20), 0], 19), ([chain(20), chain(20), 0], 19)],
    "tested": [([chain(3), chain(20), 0, 0], 19), ([chain(20), chain(25), 0, 19], 19), ([chain(3), [[18, 0]] * 3, 0, 0], None)],
    "copies": [([chain(18), chain(20, 77), 0], 77), ([chain(2), chain(3, 77), 0], -1)],
}


def compared(source, name, cases):
    """Run the source and the Wasm interpreter on concrete tables."""
    output = subprocess.check_output([ROOT / "gooxedo", "goals", source, name, "--library", "--wasm", "-O2"], text=True)
    path = Path(output.splitlines()[-1])
    target = (path / "Target.bend").read_text()
    at = target.index("\nlaw execution:")
    runner = "walk_tables" if name != "once" else "walk"
    assert f"W.{runner}(code()" in target[at:], name
    # The unfinished goals are not needed to evaluate both sides.
    (path / "Target.bend").write_text(target[:at] + "\n")
    addresses = target[target.index("def inputs("):].splitlines()[0].count(": Nat")
    lines = []
    for args, wanted in cases:
        source_args = ", ".join(literal(a) for a in args)
        pointers = ", ".join(f"{4096 * i}n" for i in range(1, addresses - sum(type(a) is int for a in args) + 1))
        last = f", {literal(args[0])}" if runner == "walk" else ""
        lines.append(f"[W.{runner}(T.code(), T.inputs({source_args}, {pointers}), 64n{last}), "
                     f"G.eval(C.tree(), C.inputs({source_args}), S.Exact{{}})] == [{answer(wanted)}, {answer(wanted)}]")
    laws = "\n".join(f"law run{i}:\n  {{{line} : List<&2, S.Value>}}\n\ndef run{i}():\n  {{==}}\n" for i, line in enumerate(lines))
    (path / "Runs.bend").write_text("""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T

""" + laws)
    subprocess.run(["bend", "Runs.bend"], cwd=path, check=True, stdout=subprocess.DEVNULL)
    shutil.rmtree(path)
    return len(cases)


def literal(value):
    return f"{value}n" if type(value) is int else "[" + ", ".join(map(literal, value)) + "]"


def answer(value):
    return "S.Fault{}" if value is None else "S.boundary(True{}, 0n)" if value < 0 else f"S.word({value}n)"


def bounds(compiler):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "walks.goose"
        source.write_text(SOURCE)
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3 and n["origin"] < 0}
        for name, (walk, walks) in WALKS.items():
            function = capture.capture_root(ir, roots[name]).evidence["functions"][0]
            assert (function["walk"], function.get("walks")) == (walk, walks), (name, function)
            subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], check=True, stdout=subprocess.DEVNULL)
        for name, why in UNSUPPORTED.items():
            try:
                capture.capture_root(ir, roots[name])
            except ValueError as exc:
                assert why in str(exc), (name, exc)
            else:
                raise AssertionError(f"accepted {name}")
        with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", os.cpu_count()))) as pool:
            count = sum(pool.map(lambda case: compared(source, *case), RUNS.items()))
        for key in ("revision", "receiver", "writer", "extension", "append_field"):
            try:
                capture.walk_parameters({**function, key: 0})
            except ValueError as exc:
                assert "read-only query" in str(exc), exc
            else:
                raise AssertionError(f"accepted two search limits with {key}")
    print("Bound", len(WALKS), "callers to the tables of their arguments and compared", count, "runs")


def changed_receipts(folder, receipt):
    """The statement must name the searched tables in the captured order."""
    args = (receipt["wasm"], receipt["signature"], receipt["function"], receipt["contracts"])
    proof = (folder / "Proof.bendtt").read_text()
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        evidence = json.loads(path.read_bytes())
        root = evidence["functions"][0]
        assert root["walks"] == [[0, 0], [1, 0]]

        def rejected(label):
            try:
                kernel.audit(case, *args)
            except (ValueError, KeyError, TypeError):
                return
            raise AssertionError(f"accepted {label}")

        path.write_text(json.dumps(evidence))
        kernel.audit(case, *args)
        cases = [None, [], [[0, 0]], [[1, 0], [0, 0]], [[0, 0], [0, 0]], [[0, 0], [2, 0]], [[0, 0], [1, 1]], {"0": [0, 0]}]
        for wrong in cases:
            changed = {k: v for k, v in root.items() if k != "walks"}
            if wrong is not None:
                changed["walks"] = wrong
            path.write_text(json.dumps({**evidence, "functions": [changed, *evidence["functions"][1:]]}))
            rejected(f"walks {wrong}")
        path.write_text(json.dumps(evidence))

        texts = [
            # The proof may not fall back to one budget for both loops.
            ("Target_3a_execution", "(Wasm_3a_walk__tables Target_3a_code (Target_3a_inputs x0 x1 x2 x3 x4 x5 x6) x7)",
             "(Wasm_3a_walk Target_3a_code (Target_3a_inputs x0 x1 x2 x3 x4 x5 x6) x7 x0)"),
            ("Target_3a_execution", "Target_3a_inputs x0 x1", "Target_3a_inputs x1 x0"),
            ("Target_3a_execution", "Capture_3a_inputs x0 x1", "Capture_3a_inputs x1 x0"),
            ("Target_3a_inputs", "x0", "x1"),
        ]
        for label, old, new in texts:
            start = proof.index("\n" + label + " :")
            end = proof.index("\n\n", start) if "\n\n" in proof[start:] else len(proof)
            at = proof.rindex(old, start, end) if label.endswith("inputs") else proof.index(old, start, end)
            (case / "Proof.bendtt").write_text(proof[:at] + new + proof[at + len(old):])
            rejected(f"{old} as {new}")
    print("Rejected", len(cases), "changed search lists and", len(texts), "changed statements")


def source_changes(folder):
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["left"] in nodes]
    names = [nodes[n["first"]] for n in calls]
    tables = {n["symbol"] for n in names}
    assert len(tables) == 2 and captured.evidence["functions"][0]["walks"] == [[0, 0], [1, 0]]
    left, right = sorted(names, key=lambda n: n["id"])
    # Swapping both records keeps two tables but reverses their order.
    left["symbol"], right["symbol"] = right["symbol"], left["symbol"]
    swapped = capture.capture_root(ir, root)
    assert swapped.evidence["functions"][0]["walks"] == [[1, 0], [0, 0]]
    left["symbol"] = right["symbol"]
    single = capture.capture_root(ir, root)
    assert single.evidence["functions"][0]["walk"] == [0, 0] and "walks" not in single.evidence["functions"][0]
    print("Swapped and merged records change the captured search limits")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/table_budgets.mjs", folder], check=True)
    source_changes(folder)
    changed_receipts(folder, receipt)
    for goal, cases in {
        "crossed": [("search the first table twice", "2001210a", "2000210a"),
                    ("start the second search again", "200621040c00", "200221040c00")],
        "enter": [("search the second table twice", "2000210a", "2001210a")],
        "exhausted": [("lose the second back edge", "21040c000b0b2004", "21040c010b0b2004")],
    }.items():
        reject_wasm(folder, receipt, cases, goal)


def verify(compiler):
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/table_budgets"
    output = subprocess.check_output(
        [cli, "batch", source / "budgets.goose", source / "plan.json", "--wasm", "-O2"], text=True)
    receipt = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", receipt, "--require-current"], check=True)
    check(receipt.parent)
    bounds(compiler)


if __name__ == "__main__":
    verify(os.environ["GOOSEW"])
