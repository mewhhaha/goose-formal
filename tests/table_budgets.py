"""Check that every search is bounded by the table that it reads."""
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
struct Out { found: i64 }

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

fn once(a: const Tree&, start: i64) -> i64 { return rows(a, rows(a, start)); }
fn records(a: const Tree&, b: const Tree&, start: i64) -> i64 { return rows(b, rows(a, start)); }
fn swapped(a: const Tree&, b: const Tree&, start: i64) -> i64 { return rows(a, rows(b, start)); }
fn types(a: const Tree&, p: const Pool&, start: i64) -> i64 { return items(p, rows(a, start)); }
fn fields(p: const Pool&, start: i64) -> i64 { return others(p, items(p, start)); }
fn nested(a: const Tree&, b: const Tree&, start: i64) -> i64 { return records(b, a, start); }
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
}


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
        try:
            capture.capture_root(ir, roots["writes"])
        except ValueError as exc:
            assert "table access in an update" in str(exc), exc
        else:
            raise AssertionError("accepted two searches below a write")
        for key in ("revision", "receiver", "writer", "extension"):
            try:
                capture.walk_parameters({**function, key: 0})
            except ValueError as exc:
                assert "read-only query" in str(exc), exc
            else:
                raise AssertionError(f"accepted two search limits with {key}")
    print("Bound", len(WALKS), "callers to the tables of their arguments")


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
