"""Check the location guard, its token and the optimized binary search."""
import json
from pathlib import Path
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def examples(book):
    # The token is a signed i32 in the node row. Its source is an unsigned
    # index. In the inline table, the first node is included and the end
    # node is excluded. Rows with equal firsts select the last match.
    mask = (1 << 64) - 1
    high = (1 << 63) - 1
    invalid = object()
    sites = ((0, 2, 10), (2, 5, 20), (2, 4, 30), (5, 7, 40), (7, 9, 50))
    other = ((1, 2, 90),)
    # Node, node token, token source, library flag, sites, expected answer.
    # A missing source faults only on a path that needs the library flag.
    tests = [
        (-1, 0, 9, 1, sites, invalid),
        (10, 0, 9, 1, sites, invalid),
        (high, 0, 9, 1, sites, invalid),
        (0, 1, 9, 1, (), 1),
        (0, 1, 9, 1, other, 1),
        (0, -1, 9, 1, sites, -1),
        (0, -(1 << 31), 9, 1, sites, -(1 << 31)),
        (0, 2, 9, 1, sites, 2),
        (1, 1, 2, 1, other, None),
        (1, 1, 65535, 1, other, None),
        (1, 1, 1, 0, other, 1),
        (1, 1, 1, 1, other, 90),
        (2, 1, 1, 1, other, 1),
        (0, 0, 0, 1, sites, 10),
        (1, 1, 1, 1, sites, 10),
        (2, 1, 1, 1, sites, 30),
        (3, 0, 1, 1, sites, 30),
        (4, 0, 1, 1, sites, 0),
        (5, 1, 0, 1, sites, 40),
        (8, 1, 1, 1, sites, 50),
        (9, 1, 1, 1, sites, 1),
        (9, 1, 1, 1, ((-1, high, -7),), -7),
        (2, 1, 0, 1, ((0, 9, 80), (4, 9, 90), (1, 9, 99)), 80),
    ]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (node, token, source, library, inline, expected) in enumerate(tests):
            sources = table(*[(0,) * 8 + (library if j == source else 0,) for j in range(2)])
            tokens = table(*[(0,) * 6 + (source if j == token else 9,) for j in range(2)])
            nodes = table(*[(0,) * 3 + (token % (1 << 32) if j == node else 99,) for j in range(10)])
            args = sources, tokens, nodes, table(*inline), node & mask
            flag = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(expected is not None))))
            if expected is invalid:
                answer = wrap("Semantics_3a_Good", wrap("Semantics_3a_Limit", wrap("True"), 0))
            elif expected is None:
                answer = wrap("Semantics_3a_Fault")
            else:
                answer = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", expected & mask))
            for fn, want, guarded in (("Requires_3a_entry", flag, False), ("Capture_3a_tree", answer, False),
                                      ("Capture_3a_tree", answer, True)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn, guard=guarded)
                assert got == book.quote(want), (i, fn, guarded, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(tests), "location guards and token results")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "calls", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    req = Path(__file__).resolve().parents[1] / "examples/loops/library_token.json"
    assert json.loads((folder / "contracts.json").read_bytes())[1:] == json.loads(req.read_bytes())
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 32
    reject_ir(ir, root, edits, general=True)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, receipt, [
        ("zero-extend a negative token", "2009ac2103", "2009ad2103"),
        ("read a different source index", "411c6a410210fd17", "411a6a410210fd17"),
        ("divide by three", "200320047c42027f", "200320047c42037f"),
        ("exclude the first node", "290300200157450d00", "290300200153450d00"),
        ("skip the next site", "200542017c2103", "200542027c2103"),
        ("retain the high endpoint", "200521040b0c000b", "200421040b0c000b"),
        ("include the end node", "290300530541000b", "290300570541000b"),
        ("read the end as the call site", "41106a410810fd17", "41086a410810fd17"),
    ], goal="BACKEND.runs")
