"""Check the exact root relation and the conditions enforced at life_find calls."""
import json
from pathlib import Path
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def pair(a, b):
    return wrap("Semantics_3a_Pair", a, b)


def word(i):
    return wrap("Semantics_3a_Word", i % (1 << 64))


def inputs(sets, alts, a, b, results):
    mask = (1 << 32) - 1
    sets = table(*[(first & mask, count & mask) for first, count in sets])
    alts = table(*[(root & mask, 0, 0, 0, nxt & mask) for root, nxt in alts])
    empty = known = wrap("Semantics_3a_EmptyRecord")
    view = wrap("Semantics_3a_Field", 5, wrap("Semantics_3a_Table", sets),
                wrap("Semantics_3a_Field", 6, wrap("Semantics_3a_Table", alts), empty))
    for root, answer in reversed(results):
        key = pair(view, pair(word(b), pair(word(root), empty)))
        known = pair(pair(key, word(answer)), known)
    return sets, alts, a % (1 << 64), b % (1 << 64), known


def examples(book):
    # The unguarded model can answer even for a bad life_find interval.
    # Enforcing that contract must fail exactly when a call needs the interval.
    end = (-1, 0)
    one = [(31, -1)]
    chain = [(31, 1), (-7, -1)]
    hit = [(31, 0)]
    miss = [(31, -1)]
    # sets, alts, a, b, known answers, entry, direct result (None means fault)
    cases = [
        ([], [], 0, 0, [], False, None),
        ([end], [], -1, 0, [], False, None),
        ([end], [], 0, 0, [], True, 2),
        ([end], [], 0, 1, [], False, None),
        ([(-1, 1)], [], 0, -1, [], True, 0),
        ([(1, 1), end], one, 0, 1, hit, False, None),
        ([(0, 1), end], [(31, 1), (12, 2)], 0, 1, hit, False, None),
        ([(0, 1), end], [(31, 0)], 0, 1, hit, None, None),
        ([(0, 1), end], one, 0, 1, miss, True, 0),
        ([(0, 1), (0, 1)], one, 0, 1, hit, True, 2),
        # A supplied answer can differ from the actual lookup. The first
        # matching key wins and an absent numeric answer defaults to zero.
        ([(0, 1), (0, 1)], one, 0, 1, miss + hit, True, 0),
        ([(0, 1), (0, 1)], one, 0, 1, [], True, 2),
        ([(0, 1), (0, 1)], one, 0, 1, [(30, -1)], True, 2),
        ([(0, 1), (0, 1)], [(-(1 << 31), -1)], 0, 1, [(1 << 31, 0), (-(1 << 31), -1)], True, 0),
        ([(0, 2), (0, 2)], chain, 0, 1, hit + [(-7, -1)], True, 1),
        ([(0, 2), (0, 2)], chain, 0, 1, hit + [(-7, 1)], True, 2),
        ([(0, 2), (0, 2)], chain, 0, 1, miss + [(-7, -1)], True, 0),
        ([(0, 2), (1, 1)], chain, 0, 1, miss + [(-7, 1)], True, 1),
        ([(1, 1), (0, 2)], chain, 0, 1, [(-7, 1)], True, 1),
        ([(0, 1), (0, 2)], one, 0, 1, miss, False, 0),
        ([(0, 1), (-1, 1)], one, 0, 1, hit, False, 2),
        ([(0, 1), (0, -1)], one, 0, 1, hit, False, 1),
        ([(0, 1)], one, 0, 1, miss, False, 0),
        ([(-3, 0), (0, -1)], [], 0, 1, [], True, 0),
    ]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (sets, alts, a, b, answers, allowed, result) in enumerate(cases):
            args = inputs(sets, alts, a, b, answers)
            flag = fault if allowed is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(allowed))))
            value = fault if result is None else wrap("Semantics_3a_Good", word(result))
            for fn, want, guarded in (("Requires_3a_entry", flag, False), ("Capture_3a_tree", value, False),
                                      ("Capture_3a_tree", value if allowed else fault, True)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn, guard=guarded)
                assert got == book.quote(want), (i, fn, guarded, got.pretty())
            book.fuel, book.nodes = fuel, size
            got = book.quote(book.invoke("Model_3a_run", args))
            assert got == book.quote(value), (i, "Model.run", got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(cases), "root walks, guarded calls and results")


def controls(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    caller, callee = original.evidence["functions"]
    assert caller["root"] == root and callee["function"] == "life_find"
    nodes = ir["nodes"]
    edits = []
    for fn in (root, callee["root"]):
        for row in nodes.values():
            if fn <= row["id"] < nodes[fn]["next"] and row["kind"] in (12, 19, 21):
                key = "symbol" if row["kind"] == 21 else "integer"
                edits.append((row, key, row[key] + 1))
    assert len(edits) == 53
    reject_ir(ir, root, edits, general=True, known={callee["root"]: False})


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "calls", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    req = Path(__file__).resolve().parents[1] / "examples/tables/interval/conditions.json"
    assert json.loads((folder / "contracts.json").read_bytes())[1:] == json.loads(req.read_bytes())
    controls(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    # runs_start and runs_begun also execute the root. A changed body
    # can fail there before the kernel reaches the final runs theorem.
    reject_wasm(folder, receipt, [
        ("test one instead of zero at the last link", "20084100480d01", "20084101480d01"),
        ("call life_find on the left set", "20002002200041b827", "20002001200041b827"),
        ("zero extend a negative root", "280200ac10cb08", "280200ad10cb08"),
        ("count only strictly positive hits", "10cb0842005945", "10cb0842005545"),
        ("double count each hit", "200442017c2104", "200442027c2104"),
        ("use a different link cell", "41106a410410fd17", "410c6a410410fd17"),
        ("test the same count twice", "2002a741256c", "2001a741256c"),
        ("swap the matched answer", "420221030c01", "420121030c01"),
        ("count zero as shared", "20044200570d00", "20044200530d00"),
    ], goal="runs*")
