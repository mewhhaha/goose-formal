"""Check the signed column lookup, its entry guard and its fallback scan."""
import json
import sys

from changes import changed_steps, checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import DifferenceBook
from proof_terms import wrap
from stack_scan import seq, table
from step_entries import MINUS_ONE, outcome


def examples(book):
    # The first column with a matching key wins, but only past the end
    # of the source. Its value need not be a valid position in the text.
    text = seq(b"ab\ncd\ref")
    columns = ((-1, 21), (0, -17), (0, 62), (2, 55))
    absent = ((-1, 21), (1, -17), (2, 55))

    def case(want, start=6, end=7, kind=30, origin=1, length=6, lookup=columns, source=0, token=0,
             guard=None):
        sources = table((0, 0, origin, length))
        tokens = table((0, start % (1 << 32), end % (1 << 32), 0, 0, 0, source, kind))
        lookup = table(*[(key % (1 << 32), value % (1 << 32)) for key, value in lookup])
        args = text, sources, tokens, lookup, token & MINUS_ONE
        expected = wrap("Semantics_3a_Fault")
        if want is not None:
            expected = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", want & MINUS_ONE))
        if guard is None:
            guard = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(want is not None))))
        return args, guard, expected

    tests = [
        case(4), case(5, kind=0), case(1, start=3), case(2, start=2),
        case(1, start=-1), case(1, start=1), case(3, origin=4, length=3),
        case(-17, length=5), case(-17, end=99, kind=0), case(-17, start=91, end=99),
        case(4, length=5, lookup=()), case(4, length=5, lookup=absent),
        case(6, end=8, kind=0, lookup=absent), case(4, end=99, lookup=absent),
        case(None, token=-1), case(None, token=1), case(None, source=1),
        case(None, origin=1, length=(1 << 63) - 1),
        # Evaluating the loop test can itself fault before its body runs.
        case(None, start=9, guard=wrap("Semantics_3a_Fault")),
        case(None, end=9, kind=0, lookup=(), guard=wrap("Semantics_3a_Fault")),
    ]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (args, guard, answer) in enumerate(tests):
            for fn, want in (("Requires_3a_entry", guard), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(want), (i, fn, got.pretty(), book.quote(want).pretty())
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", len(tests), "token columns and entry conditions")


EDITS = [
    ("search at the exact end", "2903007c570d0042002104", "2903007c590d0042002104"),
    ("advance past equal keys", "280200ac200153450d00", "280200ac200157450d00"),
    ("accept a different key", "280200ac2001510541000b", "280200ac2001520541000b"),
    ("return the key", "41046a410410fd17410410fd17280200ac2102", "41006a410410fd17410410fd17280200ac2102"),
    ("exchange the EOF and ordinary endpoints", "2d0000ad4200520d00", "2d0000ad4200510d00"),
    ("stop at a carriage return", "410a470541000b450d01", "410d470541000b450d01"),
    ("read before the source", "29030055047f200041f602", "29030059047f200041f602"),
    ("start at two", "200320047d42017c2102", "200320047d42027c2102"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["general"] and "partial" not in receipt
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"])
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    # The newline is a valid byte literal even after a value change.
    # Check its binding to source separately from the operators and i64 constants.
    newline, = [e for e in edits if e[0]["kind"] == 12 and e[0]["type_id"] == 6]
    assert len(edits) == 24 and newline[0]["integer"] == 10
    reject_ir(ir, root, [e for e in edits if e != newline], general=True)
    reject_stale_source(folder, ir, root, original, [newline])
    examples(DifferenceBook((folder / "Proof.bendtt").read_text()))
    changed_steps(folder, receipt, EDITS, allow_abort=True, oracle="token_column.mjs")
    reject_wasm(folder, receipt, EDITS, "BACKEND.runs")
