"""Restore the two saved flag columns at exactly the selected indices."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def examples(book):
    # Both flag tables have two elements. A skipped id need not have
    # a saved flag, but it still occupies a position in the id list.
    high = (1 << 63) - 1
    bad = (1 << 32) - 1
    untouched = (11, 12)
    cases = [
        ((), (), untouched),
        ((0,), (0,), (0, 12)),
        ((1,), (high,), (11, high)),
        ((0, 1, 0), (13, high, -1), (-1, high)),
        ((1, 2), (-1,), (11, -1)),
        ((2, 1), (-1, 17), (11, 17)),
        ((2, (1 << 31) - 1), (), untouched),
        ((1,), (), None),
        ((2, 1), (17,), None),
        ((0, bad), (4, 5), None),
        ((1 << 31,), (5,), None),
    ]

    def column(values):
        return table(*[(v,) for v in values])

    def program(key, values):
        # Flags are at word 1 in a Node and word 5 in a Symbol.
        # Distinct unobserved values catch overwrites at a smaller offset.
        padding = (37,) if key == 4 else (41, 43, 47, 53, 59)
        return table(*[(*padding, v) for v in values])

    def field(key, values, rest):
        return wrap("Semantics_3a_Field", key, wrap("Semantics_3a_Table", program(key, values)), rest)

    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (ids, saved, after) in enumerate(cases):
            for symbols in (False, True):
                # Write the other column as well, so each pass has to
                # preserve the first pass's writes and the unused flags.
                changed = (ids, saved)
                other = ((1,), (29,))
                sym, node = (changed, other) if symbols else (other, changed)
                args = program(4, untouched), program(11, untouched), *map(column, (*sym, *node))
                bit = wrap("Semantics_3a_Bit", wrap(str(after is not None)))
                expected = wrap("Semantics_3a_Good", bit)
                answer = wrap("Semantics_3a_Fault")
                if after is not None:
                    results = (after, (11, 29)) if symbols else ((11, 29), after)
                    record = field(4, results[1], field(11, results[0], wrap("Semantics_3a_EmptyRecord")))
                    answer = wrap("Semantics_3a_Good", record)
                for fn, want in (("Requires_3a_entry", expected), ("Capture_3a_tree", answer)):
                    book.fuel, book.nodes = fuel, size
                    got = outcome(book, args, fn)
                    assert got == book.quote(want), (i, symbols, fn, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", 2 * len(cases), "flag walks and both returned columns")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 4
    reject_ir(ir, root, edits, general=True)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    # Both the pre and post arrays exist. Their offsets differ by one
    # array header, so the wrong snapshot still gives well-typed Wasm.
    sym, node = ("41cc046a", "41e4046a"), ("4194056a", "41ac056a")
    if receipt["function"] == "ws_apply_post_cg_flags":
        sym, node = sym[::-1], node[::-1]
    reject_wasm(folder, receipt, [
        ("other symbol snapshot", *sym),
        ("other node snapshot", *node),
        ("write the preceding symbol field", "41286a4108", "41206a4108"),
        ("write the following node field", "41086a4108", "41106a4108"),
    ], goal="BACKEND.runs")
