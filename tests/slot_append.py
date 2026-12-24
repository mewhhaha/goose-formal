"""Check a guarded write that fills a spare table row or appends one."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from changes import checked_rows, reject_ir, reject_wasm
from receiver_queries import compare
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """struct Set { rows: i64[>..]&, used: i64, other: i64[>..]&, count: i64 }
struct Other { first: i64, second: i64 }
struct Out { code: u8[>..]&, used: i64 }

inline fn put<T>(arr: T[>..]&, len: i64&, item: T) {
    if len < arr.len { arr[len] = item; } else { arr.push(item); }
    len++;
}
inline fn past<T>(arr: T[>..]&, len: i64&, item: T) {
    if len <= arr.len { arr[len] = item; } else { arr.push(item); }
    len++;
}
inline fn late<T>(arr: T[>..]&, len: i64&, item: T) {
    len++;
    if len < arr.len { arr[len] = item; } else { arr.push(item); }
}
inline fn twice<T>(arr: T[>..]&, len: i64&, item: T) {
    if len < arr.len { arr[len] = item; } else { arr.push(item); }
    len++;
    len++;
}
fn has(s: const Set&, x: i64) -> bool {
    var i = s.used - 1;
    while i >= 0 { if s.rows[i] == x { return true; } i--; }
    return false;
}
fn elsewhere(s: const Set&, x: i64) -> bool {
    var i = s.count - 1;
    while i >= 0 { if s.other[i] == x { return true; } i--; }
    return false;
}

fn add(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } put(s.rows, s.used, x); }
fn add_past(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } past(s.rows, s.used, x); }
fn add_late(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } late(s.rows, s.used, x); }
fn add_twice(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } twice(s.rows, s.used, x); }
fn wrong_table(s: Set&, x: i64) { if x < 0 || s.used >= 32 || elsewhere(s, x) { return; } put(s.rows, s.used, x); }
fn wrong_count(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } put(s.rows, s.count, x); }
fn wrong_set(s: Set&, t: const Set&, x: i64) { if x < 0 || has(t, x) { return; } put(s.rows, s.used, x); }
fn early_write(s: Set&, x: i64) { put(s.rows, s.used, x); if x < 0 || has(s, x) { return; } s.used = 0; }
fn early_count(s: Set&, x: i64) { s.used = 1; if x < 0 || has(s, x) { return; } put(s.rows, s.used, x); }
fn stale_read(s: Set&, x: i64) {
    let seen = has(s, x);
    put(s.rows, s.used, x);
    if seen { return; }
    put(s.rows, s.used, x);
}
fn relayed<T>(out: u8[>..]&, v: T) { out.push(v as u8); }
fn emit(w: Out&, op: i64) { if op == 3 { return; } relayed(w.code, op); relayed(w.code, op); }
fn no_write(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } s.used = x; }
fn constant(s: Set&, x: i64) { if x < 0 || s.used >= 32 || has(s, x) { return; } put(s.rows, s.used, 7); }
fn two_records(o: Other&, s: Set&, x: i64) { o.first = 3; if has(s, x) { return; } s.used = x; o.second = 2; }
"""
UNSUPPORTED = {
    "add_past": "slot helper: unexpected operation",
    "add_late": "slot helper: unexpected operation",
    "add_twice": "slot helper: too many operands",
    "wrong_table": "expected only a slot write to one table and its count",
    "wrong_count": "expected only a slot write to one table and its count",
    "wrong_set": "table access in an update",
    "early_write": "expected only a slot write to one table and its count",
    "early_count": "expected only a slot write to one table and its count",
    "stale_read": "expected one slot helper on the only record",
    "constant": "expected a table, its count and a local item",
}


def unsupported(compiler):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "slots.goose"
        source.write_text(SOURCE)
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3 and n["origin"] < 0}
        plan = capture.capture_root(ir, roots["add"]).extension
        assert (plan["table"], plan["count"]) == (0, 1), plan
        # A generic byte writer is an ordinary emission, not a slot write.
        assert not capture.capture_root(ir, roots["emit"]).extension
        # An update of several records can read a table in a guard, but not
        # through the slot write profile.
        several = capture.capture_root(ir, roots["two_records"])
        assert not several.extension and several.evidence["functions"][0]["stores"] == [0, 1], several.evidence["functions"][0]
        # Without a slot write the update is read one statement at a time.
        plain = capture.capture_root(ir, roots["no_write"])
        assert not plain.extension and plain.emission["steps"] and not plain.emission["pushes"], plain.emission
        for name in ("add", "emit", "two_records", "no_write"):
            subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], check=True, stdout=subprocess.DEVNULL)
        for name, why in UNSUPPORTED.items():
            try:
                capture.capture_root(ir, roots[name])
            except ValueError as exc:
                assert why in str(exc), (name, exc)
            else:
                raise AssertionError(f"accepted {name}")
    print("Rejected", len(UNSUPPORTED), "slot writes with another helper, table, count or order")


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    nodes, plan = ir["nodes"], body.extension
    call, helper = nodes[plan["call"]], nodes[plan["helper"]]
    data = nodes[call["first"]]
    borrow = nodes[data["next"]]
    count, item = nodes[borrow["left"]], nodes[borrow["next"]]
    choice = nodes[nodes[helper["right"]]["first"]]
    step = nodes[choice["next"]]
    store = nodes[nodes[choice["right"]]["first"]]
    push = nodes[nodes[choice["third"]]["first"]]
    params = [nodes[helper["first"]]]
    while params[-1]["next"] != -1:
        params.append(nodes[params[-1]["next"]])
    owner = nodes[nodes[data["left"]]["left"]]
    reject_ir(ir, root, [
        (data, "symbol", count["symbol"]), (count, "symbol", data["symbol"]), (owner, "symbol", item["symbol"]),
        (borrow, "integer", 23), (item, "symbol", owner["symbol"]), (item, "coerced_type", 4),
        (nodes[choice["left"]], "integer", 40), (nodes[choice["left"]], "right", nodes[choice["left"]]["left"]),
        (step, "integer", 35), (step, "next", choice["right"]), (step, "left", store["right"]),
        (store, "integer", 34), (store, "right", params[1]["id"]), (nodes[store["left"]], "right", store["right"]),
        (push, "first", nodes[push["first"]]["next"]), (choice, "third", -1),
        (choice, "right", choice["third"]), (choice, "third", choice["right"]),
        (params[2], "type_id", 4), (helper, "flags", helper["flags"] | 8),
    ])


def changed_receipts(folder, receipt):
    """The evidence must name the captured call, its helper and both fields."""
    signature = receipt["signature"]
    plan = signature["extension"]
    assert {"linear_store", "linear_load", "current_load", "column_load"} <= set(receipt["checks"])
    cases = [None, {}, True, {**plan, "extra": 0}, {**plan, "table": plan["count"], "count": plan["table"]}]
    cases += [{**plan, key: value + 1} for key, value in plan.items()]
    cases += [{**plan, "helper": plan["call"]}, {**plan, "call": plan["helper"]}]
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        evidence = json.loads(path.read_bytes())
        def audit(changed):
            kernel.audit(case, receipt["wasm"], changed, receipt["function"], receipt.get("contracts"))

        path.write_text(json.dumps(evidence))
        audit(signature)
        for wrong in cases:
            for both in (False, True):
                changed = {**signature, "extension": wrong}
                function = evidence["functions"][0]
                function["extension"] = wrong if both else plan
                if wrong is None:
                    del changed["extension"]
                    if both:
                        del function["extension"]
                path.write_text(json.dumps(evidence))
                try:
                    audit(changed)
                except (ValueError, KeyError, TypeError):
                    pass
                else:
                    raise AssertionError(f"accepted {wrong}")
    print("Rejected", 2 * len(cases), "changed slot descriptions")


def models(folder):
    """Change only the model. The translation law must notice each error."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(shutil.copytree(folder, Path(work) / "proof"))
        compare(path)
        model = path / "Model.bend"
        original = model.read_text()
        for label, old, new in [
            ("lost guard", "fn440933(v0, v1)), v0,", "S.bit(False{})), v0,"),
            ("search for the count", "fn440933(v0, v1)), v0,", "fn440933(v0, S.member(v0, 14n))), v0,"),
            ("append the count", "R.cons(v1, R.empty())", "R.cons(S.member(v0, 14n), R.empty())"),
        ]:
            assert original.count(old) == 1, label
            model.write_text(original.replace(old, new))
            run = subprocess.run(["bend", "Compare.bend", "--verdict"], cwd=path, capture_output=True, text=True)
            assert run.returncode and "SOME PROOFS FAIL" in run.stdout + run.stderr, (label, run)
    print("Bend rejected a lost guard, a wrong search and a wrong value")


def check(folder, compiler):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    # The search returns a Boolean. The other two callees resolve addresses.
    search, = {c["function_index"] for c in receipt["wasm"]["callees"] if c["results"] == ["bool"]}
    subprocess.run(["node", ROOT / "tests/slot_append.mjs", folder, str(search)], check=True)
    source_changes(folder)
    changed_receipts(folder, receipt)
    models(folder)
    reject_wasm(folder, receipt, [("limit of 33", "4220590d00", "4221590d00")], "SlotMachine.open", isolated=True)
    reject_wasm(folder, receipt, [
        ("return after a miss", "450d010b0c010b", "450d000b0c010b"),
        ("count twice", "42017c2108", "42027c2108"),
        ("store the old value", "2009370300", "200a370300"),
        ("lose the append", "20022004360204", "20022002360204"),
    ], "SlotMachine.missed", isolated=True)
    unsupported(compiler)
