"""Read both lifetime tables back after a probe or a sorted insertion."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def atom(k, *args):
    return wrap("Semantics_3a_" + k, *args)


def record(*fields):
    value = atom("EmptyRecord")
    for number, item in reversed(fields):
        value = atom("Field", number, item, value)
    return atom("Good", value)


def depths():
    # An ignored depth does not even inspect the starting index.
    high = (1 << 63) - 1
    for data, start, depth, after in [
        ([], -1, 0, []),
        ([2, 4], high, -1, [2, 4]),
        ([], 0, 7, [7]),
        ([], -1, 1, None),
        ([2, 4], -1, 1, None),
        ([2, 4], 3, 1, None),
        ([2, 4], 2, 1, [2, 4, 1]),
        ([2, 4], 0, 1, [1, 2, 4]),
        ([2, 4], 0, 3, [2, 3, 4]),
        ([2, 4], 0, 4, [2, 4]),
        ([2, 4], 0, high, [2, 4, high]),
        ([3, 5, 6], 1, 3, [3, 3, 5, 6]),
    ]:
        rows = table(*[(v,) for v in data])
        args = rows, start % (1 << 64), depth % (1 << 64)
        answer = atom("Fault") if after is None else record((174, atom("Table", table(*[(v,) for v in after]))))
        yield args, after is not None, answer


def probes():
    high, last = (1 << 63) - 1, (1 << 31) - 1
    # The slot table is addressed with (length - 1), the other table
    # with a separate mask. A three-row table can cycle despite a hole.
    empty, used, other = (7, (1 << 32) - 1, 2), (8, 4, 3), (9, 0, 5)
    free, full = [empty], [used, other]
    for slots, key, index, frame, count, mask, permit, dest in [
        ([], 0, 1, 2, 0, 1, False, None),
        (free, 0, 1, 2, 0, 1, True, 0),
        (free, -1, 1, 2, -1, 1, True, 0),
        (free, 3, 1, 2, 0, 3, False, None),
        (free, 1, last, -1 - last, high - 1, 1, True, 0),
        (free, 1, last + 1, 0, 0, 1, False, None),
        (free, 1, 0, -2 - last, 0, 1, False, None),
        (free, 1, 0, 0, high, 1, False, None),
        (full, 1, 3, 5, 2, 1, None, None),
        ([used, empty, other], 0, 1, 2, 2, 1, None, None),
        ([used, empty, other], 2, 1, 2, 2, 1, None, None),
        ([used, empty], 0, 1, 2, 1, 1, True, 1),
        ([empty, other], 1, 1, 2, 1, 1, True, 0),
        ([used, other, empty, used], 3, 1, 2, 3, 1, True, 2),
    ]:
        args = (table(*slots), count % (1 << 64), table(*full), mask,
                key % (1 << 64), index % (1 << 64), frame % (1 << 64))
        answer = atom("Fault")
        if permit:
            main, recent = slots.copy(), full.copy()
            main[dest] = recent[key & mask] = (key, index % (1 << 32), frame % (1 << 32))
            answer = record((35, atom("Table", table(*main))), (36, atom("Word", count + 1)),
                            (230, atom("Table", table(*recent))), (236, atom("Word", mask)))
        yield args, permit, answer


def examples(book, name):
    tests = depths if name == "life_depth_note" else probes
    fuel, size, limit = book.fuel, book.nodes, sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (args, permit, answer) in enumerate(tests(), 1):
            # A probe that exhausts the loop bound faults in the guard too.
            allowed = atom("Fault") if permit is None else atom("Good", atom("Bit", wrap(str(permit))))
            for fn, want in (("Requires_3a_entry", allowed), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(want), (name, i, fn, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, "entries and complete records for", name)

def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    summary = name == "life_summary_insert"
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    if not summary:
        assert "inserted" in receipt["claims"] and "LoopAgreement.bend" in receipt["artifacts_sha256"]
    ir, root, original = checked_rows(folder)
    assert original.reading == "="
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == (10 if summary else 15)
    reject_ir(ir, root, edits)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    if summary:
        changes = [
            ("include one fewer slot", "42208842017d2109", "42208842027d2109"),
            ("overwrite a slot holding index zero", "28020041004e450d01", "28020041004a450d01"),
            ("skip a probe", "200a42017c200983", "200a42027c200983"),
            ("increment the count twice", "29030042017c2109", "29030042027c2109"),
        ]
    else:
        changes = [
            ("also insert zero", "20024200550d00", "20024200590d00"),
            ("skip a depth", "200342017c21030c", "200342027c21030c"),
            ("stop at a different depth", "2002510541000b450d00", "2002520541000b450d00"),
            ("read the row before the source", "200442017d2206", "200442027d2206"),
        ]
    reject_wasm(folder, receipt, changes, goal="BACKEND.runs")
