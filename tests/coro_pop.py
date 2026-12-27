"""A saved cursor can shorten the path. It must never extend it."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from step_entries import MINUS_ONE, MAX_COUNT, outcome, rows


def cases(book):
    # Distinct cells catch both a wrong prefix and a changed field order.
    entries = [rows(1, 2, 3, 4), rows(5, 6, 7, 8), rows(9, 10, 11, 12)]
    saved = [1 << 63, MINUS_ONE, 0, 1, 2, 3, 4, (1 << 32) - 1, 1 << 32, MAX_COUNT]
    fuel, nodes = book.fuel, book.nodes
    limit = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for size in range(len(entries) + 1):
            for cursor in saved:
                book.fuel, book.nodes = fuel, nodes
                args = rows(*entries[:size]), cursor
                allowed = outcome(book, args, "Requires_3a_entry")
                assert allowed.pretty() == "S.Good{S.Bit{True{}}}", (args, allowed.pretty())
                actual = outcome(book, args, "Capture_3a_tree")
                kept = entries[:min(cursor, size)]
                table = wrap("Semantics_3a_Table", rows(*kept))
                record = wrap("Semantics_3a_Field", 145, table, wrap("Semantics_3a_EmptyRecord"))
                expected = book.quote(wrap("Semantics_3a_Good", record))
                assert actual == expected, (size, cursor, actual.pretty(), expected.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", (len(entries) + 1) * len(saved), "saved cursors and exact retained paths")


def changes(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "="
    operators = {42: 40, 40: 42, 52: 53}
    edits = [(n, "integer", operators[n["integer"]]) for n in ir["nodes"].values() if n["kind"] == 19]
    assert len(edits) == 3
    reject_ir(ir, root, edits)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert "total" in record["checks"] and "partial" not in record
    cases(ClosedBook((folder / "Proof.bendtt").read_text()))
    changes(folder)
    reject_wasm(folder, record, [
        ("skip cursor zero", "2001420059047f", "2001420055047f"),
        ("grow instead of shrinking", "422088200155", "422088200153"),
        ("truncate at zero", "2001220e420053", "4200220e420053"),
        ("publish the old length", "20032006360204", "20032005360204"),
    ], goal="BACKEND.ran")
