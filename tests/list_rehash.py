"""Whole-table snapshots used by a procedure that clears, fills and probes."""
import json
from pathlib import Path
import runpy
import sys
import tempfile

from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from rehash_results import full, reject_result
from stack_scan import table
from step_entries import outcome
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


def controls(folder, target, field):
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
    limit = {"limit": ["rows", 0, field], "loops": []}
    assert entry["loops"] == [limit, {"fill": field}, {**limit, "loops": [limit]}]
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


def bounds(book, enabled, disabled, mask, field):
    # Evaluate each bound separately, since a short table fails the
    # count comparison on both sides of the actual doubling threshold.
    entry = book.quote(book.invoke("Requires_3a_entry", ()))
    both, count_test, rest = entry.args
    more, length_test, _ = rest.args
    assert both == more == book.quote(wrap("Semantics_3a_And"))
    exact = wrap("Semantics_3a_Exact")
    for count, valid in (((1 << 30) - 2, True), ((1 << 30) - 1, False), (mask, False)):
        env = book.invoke("Capture_3a_inputs", (table(), count))
        got = book.invoke("Goose_3a_eval", (book.unquote(count_test), env, exact))
        assert book.quote(got) == book.quote(enabled if valid else disabled), count
    # Substitute a scalar length for the row count at the u32 boundary.
    op, size, maximum = length_test.args
    assert size == book.quote(wrap("Goose_3a_Length", wrap("Goose_3a_Member", 0, field)))
    env = book.invoke("Capture_3a_inputs", (table(), 0))
    upper = book.invoke("Goose_3a_eval", (book.unquote(maximum), env, exact))
    for n, valid in (((1 << 32) - 1, True), (1 << 32, False)):
        word = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", n))
        got = book.invoke("Semantics_3a_binary", (book.unquote(op), exact, word, upper))
        assert book.quote(got) == book.quote(enabled if valid else disabled), n


def examples(book, field, minimum):
    mask = (1 << 64) - 1
    summary = field == 35
    empty = (mask, (1 << 32) - 1, (1 << 32) - 1 if summary else 0)
    enabled = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap("True")))
    disabled = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap("False")))
    fuel, nodes, limit = book.fuel, book.nodes, sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 40000))
        bounds(book, enabled, disabled, mask, field)
        half = minimum // 2
        for n, count, admitted in ((0, 0, True), (0, 1, False), (1, 1, True), (2, mask, False),
                                   (2, 1 << 30, False), (minimum, 0, True), (minimum + 1, 0, summary),
                                   (minimum + 1, half - 1, summary), (minimum + 1, half, True)):
            book.fuel, book.nodes = fuel, nodes
            args = table(*([()] * n)), count
            got = outcome(book, args, "Requires_3a_entry")
            assert got == book.quote(enabled if admitted else disabled), (n, count)
        last, wrapped = (minimum - 1, 0, 19), (2 * minimum - 1, 7, 23)
        skip = (0, 1 << 31, 31)
        # A too-large original table can still fit if the excess rows
        # are vacant. The summary guard allows any occupancy, as the
        # length comparison ensures enough space on the rebuild path.
        for rows, admitted in (([skip] * (minimum + 1), True), ([last] * minimum + [skip], True),
                               ([skip] + [last] * (minimum + 1), summary)):
            book.fuel, book.nodes = fuel, nodes
            got = outcome(book, (table(*rows), 0), "Requires_3a_entry")
            assert got == book.quote(enabled if admitted else disabled), (len(rows), admitted)
        cases = [([], 0, []), ([skip], 0, []), ([last, skip, wrapped, (mask, 9, 100)], 3,
                  [(minimum - 1, last), (0, wrapped), (1, (mask, 9, 100))])]
        if summary:
            # At the exact threshold the table grows. The extra row
            # makes room for insertion without reserving any new slots.
            cases.extend([([last, skip], 0, [(minimum - 1, last)]),
                          ([last, skip, wrapped], 0, None)])
        for rows, count, inserted in cases:
            book.fuel, book.nodes = fuel, nodes
            args = table(*rows), count
            assert outcome(book, args, "Requires_3a_entry") == book.quote(enabled)
            result = rows if inserted is None else [empty] * minimum
            for slot, row in inserted or []:
                result[slot] = row
            rest = wrap("Semantics_3a_Field", field + 1, wrap("Semantics_3a_Word", count), wrap("Semantics_3a_EmptyRecord"))
            record = wrap("Semantics_3a_Field", field, wrap("Semantics_3a_Table", table(*result)), rest)
            want = book.quote(wrap("Semantics_3a_Good", record))
            for name in ("Model.run", "Capture.tree"):
                book.fuel, book.nodes = fuel, nodes
                if name == "Model.run":
                    got = book.quote(book.invoke("Model_3a_run", args))
                else:
                    got = outcome(book, args, "Capture_3a_tree")
                assert got == want, (name, rows)
    finally:
        sys.setrecursionlimit(limit)
    print("Checked entry bounds, signed vacancies, collisions and all", minimum, "slots")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    full(receipt)
    summary = receipt["function"] == "life_summary_reserve"
    field, minimum = (35, 2048) if summary else (57, 1024)
    # The closed evaluator constructs each concrete row twice, once from
    # the model and once from the source. Summary tables start at 2,048.
    budget = 8 if minimum == 2048 else 4
    examples(ClosedBook((folder / "Proof.bendtt").read_text(), budget=budget), field, minimum)
    scope(folder, receipt)
    if not summary:
        readers()
    controls(folder, receipt["wasm"], field)
    reject_body_uses(folder, 45 if summary else 40)
    reject_result(folder, "ListCopy_3a_fresh", "ListCopy_3a_rebuilt", [
        ("snapshot length", "(Semantics_3a_rows x1)", "(.Zero, ())"),
        ("mask", "(Signed_3a_mask x0)", "x0"),
    ])
    extra = [
        ("reservation threshold", "42017c7e55450d00", "42017c7e59450d00"),
        ("initial capacity", "42801021110240", "42800821110240"),
    ] if summary else []
    reject_wasm(folder, receipt, MUTATIONS + extra, "BACKEND.runs_started")
