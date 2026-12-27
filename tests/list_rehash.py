"""Whole-table snapshots used by a procedure that clears, fills and probes."""
import json
from pathlib import Path
import runpy
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel


HEADER = """struct Row { key: i64 = -1, set: i32 = -1, count: i32 = 0 }
root struct State { slots: Row[>..] = [], count: i64 = 0 }
fn main() {}
"""
BODY = """
fn rebuild(s: State&) {
    var size: i64 = 2;
    while size <= 2 * (s.count + 1) { size <<= 1; }
    var old: Row[>..] = [];
    old.append(s.slots);
    s.slots.clear();
    s.slots.resize(size, Row {});
    let mask = size - 1;
    for entry in old {
        if entry.set < 0 { continue; }
        var slot = entry.key & mask;
        while s.slots[slot].set >= 0 { slot = (slot + 1) & mask; }
        s.slots[slot] = entry;
    }
}
"""


def readers():
    from read_rehash import check_cases
    bound = "expected a loop that moves through a table"
    cases = {
        "rebuild": (BODY, None),
        "factor": (BODY.replace("2 *", "3 *"), bound),
        "offset": (BODY.replace("s.count + 1", "s.count + 2"), bound),
        "step": (BODY.replace("<<= 1", "<<= 2"), bound),
        "twice": (BODY.replace("s.slots.clear();", "old.append(s.slots); s.slots.clear();"), "one scan"),
        "mutated": (BODY.replace("s.slots.clear();", "old.clear(); s.slots.clear();"), "one scan"),
        "accessed": (BODY.replace("let mask = size", "let mask = old.len"), "one scan"),
        "source": (BODY.replace("for entry in old", "for entry in s.slots"), "one scan"),
        "nonempty": (BODY.replace("= [];", "= [Row {}];"), "fresh local"),
    }
    check_cases(HEADER, cases)
    print("Both readers rejected", len(cases) - 1, "changes to sizing or use of the copy")


def controls(folder, target):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    entry = original.evidence["functions"][0]
    scan, = (n for n in nodes.values() if n["kind"] == 29)
    copy = nodes[scan["left"]]
    local, = (n for n in nodes.values() if n["kind"] == 10 and n["symbol"] == copy["symbol"])
    loop, = (n for n in nodes.values() if n["kind"] == 28 and n["next"] == local["id"])
    test, shift = nodes[loop["left"]], nodes[nodes[loop["right"]]["first"]]
    product = nodes[test["right"]]
    append = nodes[local["next"]]
    data = nodes[nodes[append["first"]]["next"]]
    item = nodes[scan["first"]]
    assign = kernel.siblings(nodes[scan["right"]]["first"], nodes)[-1]
    value = nodes[assign["right"]]
    reject_ir(ir, root, [
        (test, "integer", 39), (product, "integer", 21), (nodes[product["left"]], "integer", 3),
        (nodes[shift["right"]], "integer", 2), (local, "flags", local["flags"] & ~1),
        (nodes[local["left"]], "integer", 2), (nodes[local["right"]], "first", data["id"]),
        (append, "type_id", 5), (nodes[append["first"]], "symbol", item["symbol"]),
        (data, "type_id", 5), (copy, "symbol", item["symbol"]), (copy, "type_id", 5),
        (item, "flags", 1), (item, "type_id", 5), (value, "symbol", local["symbol"]),
        (value, "type_id", 5), (assign, "integer", 38),
    ])
    limit = {"limit": ["rows", 0, 57], "loops": []}
    assert entry["loops"] == [limit, {"fill": 57}, {**limit, "loops": [limit]}]
    groups = [(0, kernel.projected_fields(original.evidence, original.projected))]
    kernel.audit_procedure(original.evidence, entry, entry["emission"], groups, target)
    # The independent projection must not justify a placement from a
    # mutable or unrelated element, even if the source reader is bypassed.
    evidence = original.evidence
    saved = {n["id"]: n for n in evidence["nodes"]}
    for node, key, wrong in ((item, "flags", 1), (copy, "symbol", item["symbol"]),
                              (value, "symbol", local["symbol"]), (append, "type_id", 5)):
        n = saved[node["id"]]
        before, n[key] = n[key], wrong
        try:
            kernel.projected_fields(evidence, original.projected)
        except ValueError:
            pass
        else:
            raise AssertionError(f"unjustified whole-row assignment after change at {n['id']}.{key}")
        finally:
            n[key] = before


MUTATIONS = [
    ("doubling comparison", "42017c7e57450d01", "42017c7e53450d01"),
    ("doubling shift", "20114201862111", "20114202862111"),
    ("local header", "2003220621072303", "2004220621072303"),
    ("byte count", "2007ad42107e2113", "2007ad42087e2113"),
    ("copy source", "200a2012a72007", "200a2011a72007"),
    ("copy shift", "2007410474fc0a", "2007410374fc0a"),
    ("saved cursor", "2009200b3602002006", "2009200a3602002006"),
    ("published length", "200620083602042006", "200620093602042006"),
    ("clear length", "4100210720062007360204", "4101210720062007360204"),
    ("overlapping draft", "200141286a2207", "200141186a2207"),
    ("fill key", "427f211320084108", "427e211320084108"),
    ("skip negative", "41004e0d0020032403", "41004a0d0020032403"),
    ("probe increment", "201242017c201183", "201242027c201183"),
    ("replace row width", "4110fc0a00000b2013", "4108fc0a00000b2013"),
    ("channel restoration", "2002240320012400", "2003240320012400"),
    ("frame restoration", "2002240320012400", "2002240320042400"),
]


def scope(folder, receipt):
    # The forwarding list and the channel for the copy have separate obligations.
    target = receipt["wasm"]
    assert target["empty_channels"] and target["table_snapshot"]
    def profile(meta, tags):
        instructions = {target["function_index"]: (tags, set())}
        kernel.audit_profile(None, meta, instructions, receipt["signature"])

    profile(target, {"OpenList"})
    absent = {k: v for k, v in target.items() if k != "table_snapshot"}
    for meta, tags in ((absent, {"OpenList"}), (target, set())):
        try:
            profile(meta, tags)
        except ValueError as exc:
            assert "channel reservation" in str(exc), exc
        else:
            raise AssertionError("a channel reservation must match an opening")

    saved = runpy.run_path(str(Path(__file__).resolve().parents[1] / "gooxedo"))
    captured = capture.replay_rows(folder)
    verify = saved["audit_growth_scope"]
    verify(receipt, captured)
    without = [s for s in receipt["assumptions"] if "complete copy of the input table" not in s]
    assert len(without) + 1 == len(receipt["assumptions"])
    for key, changed in [("assumptions", without), ("excluded", [])]:
        try:
            verify({**receipt, key: changed}, captured)
        except ValueError as exc:
            assert f"growth {key} mismatch" in str(exc), exc
        else:
            raise AssertionError(f"accepted weakened {key}")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "receipt.json"
        path.write_text(json.dumps({**receipt, "format": 7}))
        try:
            saved["audit_archive"](path, True, False)
        except ValueError as exc:
            assert "a table copy requires a format 8 receipt" in str(exc), exc
        else:
            raise AssertionError("downgraded reservation")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["partial"] and "total" not in receipt["checks"]
    scope(folder, receipt)
    readers()
    controls(folder, receipt["wasm"])
    reject_wasm(folder, receipt, MUTATIONS, "BACKEND.runs_started")
