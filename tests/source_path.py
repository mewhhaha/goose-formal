"""The caller preserves the selected file's offset, its length and the backing text."""
import json
import sys

from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import seq, table
from step_entries import outcome


def examples(book):
    data = seq([97, 0, 98, 99, 255])
    files = table((2, 3), (0, 5), (5, 0), (1, 2), (3, 3), (-1, 1),
                  (1, -1), ((1 << 63) - 1, 1), (0, 0), (0, 1 << 32))
    rows = (3, 0, 1, 2, 65535, 10, 4, 5, 6, 7, 8, 9)
    tokens = table(*[(0,) * 6 + (sid,) for sid in rows])
    empty = (0, 0, seq([]))
    tests = [
        (-1, empty), (-(1 << 63), empty), (len(rows), empty), ((1 << 32) + 1, empty),
        ((1 << 63) - 1, empty), (0, (1, 2, data)), (1, (2, 3, data)), (2, (0, 5, data)),
        (3, (5, 0, data)), (4, empty), (5, empty), (6, None), (7, None), (8, None),
        (9, None), (10, (0, 0, data)), (11, None),
    ]
    limit = sys.getrecursionlimit()
    fuel, size = book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for index, result in tests:
            args = data, files, tokens, index % (1 << 64)
            flag = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(result is not None))))
            answer = (wrap("Semantics_3a_Fault") if result is None else
                      wrap("Semantics_3a_Good", wrap("Semantics_3a_View", *result)))
            for entry, expected in (("Requires_3a_entry", flag), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, entry)
                assert got == book.quote(expected), (index, entry, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(tests), "token bounds, source path guards and returned slices")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "compiled"} <= set(record["checks"]) and "partial" not in record
    reject_body_uses(folder, 24)
    ir, root, _ = checked_rows(folder)
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (19, 22)]
    assert len(edits) == 7
    reject_ir(ir, root, edits)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, record, [
        ("reject token zero", "53047f4101", "57047f4101"),
        ("accept the first absent token", "590b450d00", "550b450d00"),
        ("read token data from the source table", "0b200041f60210fd17410c", "0b200041f60210fd174108"),
        ("read the preceding token field", "10fd17411c", "10fd17411a"),
        ("sign extend the source id", "2f0100ad", "2e0100ad"),
        ("accept the first absent source", "59450d00", "55450d00"),
        ("read source data from the token table", "0b200041f60210fd174108", "0b200041f60210fd17410c"),
        ("change the source stride", "41c1006c", "41c2006c"),
        ("use the start for the length", "41086a4108", "41006a4108"),
        ("subtract the length", "2903007c", "2903007d"),
        ("reject an empty path", "5620052003", "5a20052003"),
        ("reject a path reaching the end", "56720440", "5a720440"),
        ("require both slice failures", "720440419a01", "710440419a01"),
        ("point to the end of the path", "2004a76a", "2005a76a"),
        ("add the start to the end", "7d422086", "7c422086"),
    ])
