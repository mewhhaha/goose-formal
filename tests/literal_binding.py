"""The first matching binding ends the walk, even before the typed prefix ends."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def examples(book):
    # Rows are parameter, unrelated value, next link and literal flag.
    first = (12, 777, 1, 0)
    last = (14, 333, -1, 0)
    broken = (12, 555, 3, 0)
    loop = (12, 555, 0, 0)
    high = (1 << 63) - 1
    low = -(1 << 63)
    # Set the given flag only on an admitted row that was selected for writing.
    trials = [
        ([], -1, 1, 0, True, None),
        ([], 0, 1, 0, False, None),
        ([last], 1, 14, 0, False, None),
        ([last], 0, 15, 0, True, None),
        ([broken], 0, 14, 0, False, None),
        ([broken], 0, 12, 0, True, 0),
        ([loop], 0, 12, low, True, 0),
        ([loop], 0, 14, 0, None, None),
        ([first, last], 0, 14, 1, True, 1),
        ([first, last], 0, 14, 2, True, None),
        ([first, last], 0, 14, high, True, None),
        ([first, last], 1, 12, 0, True, None),
        ([first, (12, 456, 0, 0)], 0, 12, 1, True, None),
        ([first, (12, 456, 0, 0)], 1, 12, 0, True, 1),
        ([(low, 51, -1, 1)], 0, low, 0, True, 0),
        ([(high, 51, -1, 0)], 0, high, 0, True, 0),
    ]
    fault = wrap("Semantics_3a_Fault")
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (data, start, wanted, typed, permit, change) in enumerate(trials):
            args = (table(*data), *(x % (1 << 64) for x in (start, wanted, typed)))
            test = fault if permit is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(permit))))
            answer = fault
            if permit:
                after = [(*row[:3], 1) if j == change else row for j, row in enumerate(data)]
                fields = wrap("Semantics_3a_Field", 56, wrap("Semantics_3a_Table", table(*after)), wrap("Semantics_3a_EmptyRecord"))
                answer = wrap("Semantics_3a_Good", fields)
            for fn, expected in (("Requires_3a_entry", test), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(expected), (i, fn, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(trials), "binding walks and the complete returned table")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 6
    reject_ir(ir, root, edits, general=True)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, receipt, [
        ("skip the first row", "20044200530d01", "20044200570d01"),
        ("invert the parameter test", "290300200251450d00", "290300200252450d00"),
        ("include one more typed row", "20052003530d00", "20052003570d00"),
        ("write the neighbouring byte", "41186a410110fd17", "41176a410110fd17"),
        ("clear the literal flag", "410121092008", "410021092008"),
        ("read the wrong link", "41106a410810fd17", "41086a410810fd17"),
        ("increment twice", "200542017c2105", "200542027c2105"),
    ], goal="BACKEND.runs")
