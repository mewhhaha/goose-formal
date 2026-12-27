"""Check the depth limit and the two table reads in validation_checkfree."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def cases(book):
    limit = sys.getrecursionlimit()
    fuel, size = book.fuel, book.nodes
    flag = 1 << 20

    def value(answer):
        if answer is None:
            return wrap("Semantics_3a_Fault")
        return wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(answer))))

    # A missing row on the path is outside the entry condition. A cycle
    # can instead exhaust the visits given to both the test and the body.
    examples = [
        ([], [], -1, True, False),
        ([], [], 0, False, None),
        ([(0, -1)], [], 0, True, False),
        ([(0, -(1 << 31))], [], 0, True, False),
        ([(flag, (1 << 31) - 1)], [], 0, True, True),
        ([(flag - 1, 2)], [-1], 0, False, None),
        ([(0, 0)], [-1], 0, True, False),
        ([(0, 0)], [1], 0, False, None),
        ([(0, 0)], [0], 0, None, None),
        ([(0, 0), (flag, -1)], [1], 0, True, True),
        ([(0, 1), (flag, -1)], [-1, 1], 0, True, True),
        ([(0, 0), (flag - 1, -1)], [1], 0, True, False),
        # A cycle fits the budget with 64 nodes. At that depth even
        # an out-of-range owner is never read as another node.
        ([(0, 0)] * 64, [0], 0, True, False),
        ([(0, i) for i in range(64)], list(range(1, 65)), 0, True, False),
    ]
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (nodes, owners, start, admitted, answer) in enumerate(examples):
            program = table(*[(0, flags, *([0] * 9), sym % (1 << 32)) for flags, sym in nodes])
            symbols = table(*[(*([0] * 7), owner) for owner in owners])
            inputs = program, symbols, start % (1 << 64)
            for name, result in (("Requires_3a_entry", admitted), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, inputs, name)
                want = book.quote(value(result))
                assert got == want, (i, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(examples), "owner walks including failed reads and a cycle")


def changes(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    other = {38: 37, 39: 40, 42: 41, 49: 51, 52: 53}
    edits = []
    for node in ir["nodes"].values():
        n = node["integer"]
        if node["kind"] == 19:
            edits.append((node, "integer", other[n]))
        elif node["kind"] == 12:
            edits.append((node, "integer", 2 * n if n == 1 << 20 else n + 1))
    assert len(edits) == 13
    reject_ir(ir, root, edits, general=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == "validation_checkfree" and record["general"]
    assert "total" in record["checks"] and "partial" not in record
    changes(folder)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, record, [
        ("skip node zero", "20064200530d01", "20064200570d01"),
        ("test a 65th node", "200742c000590d01", "200742c100590d01"),
        ("read the wrong flags", "41086a410810fd17410810fd17290300428080c000", "41106a410810fd17410810fd17290300428080c000"),
        ("include the low bit", "428080c000834200", "428180c000834200"),
        ("invert the mask test", "834200510d00", "834200520d00"),
        ("skip symbol zero", "41004e0d00", "41004a0d00"),
        ("read another owner", "41386a410810fd17", "41306a410810fd17"),
        ("count twice", "200742017c2107", "200742027c2107"),
    ], goal="BACKEND.runs")
