"""Check a guarded write of a whole record into a spare or new table row."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from changes import checked_rows, reject_ir, reject_wasm
from receiver_queries import compare
from slot_append import changed_receipts
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """struct Row { key: i64, flag: bool, value: i64, seen: bool = false }
struct Set { rows: Row[>..]&, used: i64, other: Row[>..]&, count: i64 }

inline fn put<T>(arr: T[>..]&, len: i64&, item: T) {
    if len < arr.len { arr[len] = item; } else { arr.push(item); }
    len++;
}

fn add(s: Set&, k: i64, f: bool, v: i64) {
    if k < 0 || s.used >= 8 { return; }
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.key == k && e.value == v { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v, seen: false });
}
fn passes(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used {
        let e: const Row& = s.rows[i];
        if e.flag != f { continue; }
        if e.key == k { return; }
    }
    if s.used >= 8 { return; }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn plain(s: Set&, k: i64, f: bool, v: i64) {
    if k < 0 || s.used >= 8 { return; }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn late_start(s: Set&, k: i64, f: bool, v: i64) {
    for i in 1..s.used { let e: const Row& = s.rows[i]; if e.key == k { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn fixed_end(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..8 { let e: const Row& = s.rows[i]; if e.key == k { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn other_rows(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e: const Row& = s.other[i]; if e.key == k { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn other_count(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.count { let e: const Row& = s.rows[i]; if e.key == k { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn marks(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e = s.rows[i]; if e.key == k { s.rows[i].seen = true; return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn leaves(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.key == k { break; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn stops(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.flag != f { break; } if e.key == k { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn late_pass(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.key == k { return; } if e.flag != f { continue; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn returns(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.flag != f { return; } if e.key == k { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn twice(s: Set&, k: i64, f: bool, v: i64) {
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.key == k { return; } }
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.value == v { return; } }
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
}
fn after(s: Set&, k: i64, f: bool, v: i64) {
    put(s.rows, s.used, Row { key: k, flag: f, value: v });
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.key == k { return; } }
    s.used = 0;
}
fn edits(s: Set&, k: i64, f: bool, v: i64) {
    if k < 0 { return; }
    for i in 0..s.used { let e: const Row& = s.rows[i]; if e.key == k { return; } }
    s.rows[0].key = k;
}
fn computed(s: Set&, k: i64, f: bool, v: i64) {
    if k < 0 { return; }
    put(s.rows, s.used, Row { key: k, flag: f, value: v + 1 });
}
fn compared(s: Set&, k: i64, f: bool, v: i64) {
    if k < 0 { return; }
    put(s.rows, s.used, Row { key: k, flag: k == v, value: v });
}
fn moved(s: Set&, k: i64, f: bool, v: i64) {
    if k < 0 { return; }
    put(s.rows, s.used, s.other[0]);
}
"""
UNSUPPORTED = ("late_start", "fixed_end", "other_rows", "other_count", "marks", "leaves",
               "stops", "late_pass", "returns", "twice",
               "after", "computed", "compared", "moved")


def unsupported(compiler):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "rows.goose"
        source.write_text(SOURCE)
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3 and n["origin"] < 0}
        for name in ("add", "passes", "plain"):
            entry = capture.capture_root(ir, roots[name]).evidence["functions"][0]
            assert (entry["extension"]["table"], entry["extension"]["count"]) == (0, 1), entry
            assert ("row_search" in entry) == (name != "plain"), entry
            subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], check=True, stdout=subprocess.DEVNULL)
        # A store to one column after the search is no slot write. The
        # rule for single statements reads it, with the search as a loop.
        edits = capture.capture_root(ir, roots["edits"])
        entry = edits.evidence["functions"][0]
        assert "extension" not in entry and "row_search" not in entry and len(entry["loops"]) == 1, entry
        assert "G.Revise{G.Member{0n, 0n}, G.Pair{G.Integer{0n}, G.Pair{G.Integer{0n}, G.Name{1n}}}}" in edits.definitions[-1]
        subprocess.run([ROOT / "gooxedo", "model", source, "edits", "--library"], check=True, stdout=subprocess.DEVNULL)
        for name in UNSUPPORTED:
            try:
                capture.capture_root(ir, roots[name])
            except ValueError as exc:
                print(" ", name, "-", exc)
            else:
                raise AssertionError(f"accepted {name}")
    print("Rejected", len(UNSUPPORTED), "row writes with another search, table, order or value")


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    nodes, plan = ir["nodes"], body.extension
    entry = body.evidence["functions"][0]
    call = nodes[plan["call"]]
    data = nodes[call["first"]]
    borrow = nodes[data["next"]]
    count, item = nodes[borrow["left"]], nodes[borrow["next"]]
    parts = [nodes[item["first"]]]
    while parts[-1]["next"] != -1:
        parts.append(nodes[parts[-1]["next"]])
    loop = nodes[entry["row_search"]["loop"]]
    span, block, index = nodes[loop["left"]], nodes[loop["right"]], nodes[loop["first"]]
    local = nodes[block["first"]]
    guard = nodes[local["next"]]
    leave = nodes[nodes[guard["right"]]["first"]]
    reject_ir(ir, root, [
        (data, "symbol", count["symbol"]), (count, "symbol", data["symbol"]),
        (item, "type_id", 5), (item, "left", parts[0]["right"]), (item, "first", parts[0]["next"]),
        (parts[0], "symbol", parts[1]["symbol"]), (parts[1], "next", parts[3]["id"]), (parts[-1], "next", parts[0]["id"]),
        (parts[2], "right", parts[0]["right"]), (nodes[parts[0]["right"]], "coerced_type", 4),
        (nodes[parts[6]["right"]], "type_id", 5), (parts[3], "type_id", 1),
        (span, "integer", 18), (span, "left", span["right"]), (span, "flags", span["flags"] | 1024),
        (nodes[span["left"]], "integer", 1), (nodes[span["right"]], "symbol", data["symbol"]),
        (index, "type_id", 4), (loop, "third", block["id"]), (loop, "kind", 28),
        (local, "next", -1), (guard, "third", guard["right"]), (leave, "kind", 31), (leave, "first", local["id"]),
    ])


def changed_searches(folder, receipt):
    """The evidence must also name the loop, its table and the constructor."""
    original = (folder / "capture.json").read_text()
    entry = json.loads(original)["functions"][0]
    loop, row = entry["row_search"], entry["row_constructor"]
    changes = [("row_search", v) for v in (None, {}, {**loop, "loop": loop["loop"] + 1}, {**loop, "table": 13}, {**loop, "extra": 0})]
    changes += [("row_constructor", v) for v in (None, {}, {**row, "item": loop["loop"]}, {**row, "declaration": row["declaration"] + 2})]
    changes += [("walk", v) for v in (None, [0, 13], [1, 0])]
    # A parameter list that leads back to its start must end the check too.
    changes.append(("params", "cycle"))
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        for key, wrong in changes:
            evidence = json.loads(original)
            if wrong == "cycle":
                nodes = {n["id"]: n for n in evidence["nodes"]}
                first = last = nodes[nodes[entry["root"]]["first"]]
                while last["next"] != -1:
                    last = nodes[last["next"]]
                last["next"] = first["id"]
            else:
                evidence["functions"][0].pop(key)
                if wrong is not None:
                    evidence["functions"][0][key] = wrong
            path.write_text(json.dumps(evidence))
            try:
                kernel.audit(case, receipt["wasm"], receipt["signature"], receipt["function"], receipt.get("contracts"))
            except (ValueError, KeyError, TypeError):
                pass
            else:
                raise AssertionError(f"accepted {key} = {wrong}")
    print("Rejected", len(changes), "changed searches and constructors")


def models(folder):
    """Change only the model. The translation law must notice each error."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(shutil.copytree(folder, Path(work) / "proof"))
        compare(path)
        model = path / "Model.bend"
        original = model.read_text()
        for label, old, new in [
            ("compare another column", "S.member(v8, 4n), v5", "S.member(v8, 3n), v5"),
            ("accept another marker", "S.boundary(True{}, 1n)", "S.boundary(True{}, 2n)"),
            ("store a set mark", "S.apply(~S.pair, S.word(6n), S.word(0n))", "S.apply(~S.pair, S.word(6n), S.word(1n))"),
            ("append the array as the index", "R.cons(v1, R.cons(v2,", "R.cons(v4, R.cons(v2,"),
        ]:
            assert original.count(old) == 1, label
            model.write_text(original.replace(old, new))
            run = subprocess.run(["bend", "Compare.bend", "--verdict"], cwd=path, capture_output=True, text=True)
            assert run.returncode and "SOME PROOFS FAIL" in run.stdout + run.stderr, (label, run)
    print("Bend rejected a wrong search, marker, mark and value")


def check(folder, compiler):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/guard_append.mjs", folder], check=True)
    source_changes(folder)
    changed_receipts(folder, receipt)
    changed_searches(folder, receipt)
    models(folder)
    reject_wasm(folder, receipt, [("limit of 33", "4220530d010b0c01", "4221530d010b0c01"),
                                  ("marker of -3", "427e520d01", "427d520d01"),
                                  ("start at row 1", "4200210f", "4201210f")], "GuardRowMachine.open", isolated=True)
    reject_wasm(folder, receipt, [
        ("compare another column", "41196a410810fd17410810fd17290300", "41116a410810fd17410810fd17290300"),
        ("skip a row", "42017c210f0c00", "42027c210f0c00"),
        ("return after a miss", "0c040b0b200f42017c", "0c030b0b200f42017c"),
    ], "GuardRowSearch.advance", isolated=True)
    reject_wasm(folder, receipt, [
        ("swap two cells", "2004210f200941", "2005210f200941"),
        ("store a set mark", "4100210a", "4101210a"),
        ("copy to another row", "200fa72010a7", "200fa7200fa7"),
        ("lose the append", "2009200a360204", "20092009360204"),
    ], "GuardRowMachine.missed", isolated=True)
    unsupported(compiler)
