"""Follow both node chains and check the exact stopping conditions."""
import json
from pathlib import Path
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def node(kind, integer=0, left=-1, ty=-1, symbol=0):
    mask = (1 << 32) - 1
    return (integer, 0, kind, 0, 0, 0, 0, left & mask, 0, 0, ty & mask, symbol & mask)


def symbol(ty, flags=0):
    return 0, ty, 0, 0, 0, flags


def examples(book):
    bad = object()
    exhausted = object()
    name = node(17)
    dangling = node(17, symbol=7)
    times = node(18, 23, 0)
    addr = node(18, 49, 0)
    member = node(21, left=0, ty=0, symbol=3)
    ref = node(21, left=4, ty=1, symbol=3)
    missing = node(21, left=0, ty=7, symbol=3)
    types = table((0,), (7,), (6,))
    # Nodes, symbols, left, right, expected result. The source reads the
    # right row after it has dealt with unary wrappers on the left.
    cases = [
        ([], [], -1, 0, False),
        ([], [], 0, -1, False),
        ([], [], 0, 0, bad),
        ([node(18, 23)], [], 0, 77, False),
        ([node(18, 49, 1)], [], 0, 77, bad),
        ([name], [], 0, 0, bad),
        ([name], [symbol(8)], 0, 0, bad),
        ([name], [symbol(-1)], 0, 0, True),
        ([name], [symbol(0, 8)], 0, 0, True),
        ([name], [symbol(1, 8)], 0, 0, False),
        ([name], [symbol(2, 9)], 0, 0, False),
        ([name], [symbol(2, 1)], 0, 0, True),
        ([name, dangling], [], 1, 0, False),
        ([node(17, symbol=-1)], [], 0, 0, False),
        # Advancing the left wrapper keeps the right name. Advancing
        # matching members still consumes the right one if the updated
        # left cursor now points to a wrapper.
        ([name, times], [symbol(0)], 1, 0, True),
        ([name, times, node(21, left=1, ty=0, symbol=3), member], [symbol(0)], 2, 3, True),
        ([name, times, addr], [symbol(0)], 1, 2, True),
        ([name, times, addr], [symbol(0)], 0, 2, True),
        ([name, node(18, 42, 0), times], [symbol(0)], 1, 2, False),
        ([name, member, member], [symbol(0)], 1, 2, True),
        ([name, member, ref], [], 1, 2, False),
        ([name, ref, missing], [], 1, 2, False),
        ([name, member, missing], [], 1, 2, bad),
        ([name, missing, ref], [], 1, 2, bad),
        ([name, missing, node(21, symbol=2)], [], 1, 2, False),
        ([name, member, node(21, left=0, ty=-1, symbol=3)], [symbol(0)], 1, 2, True),
        ([name, node(21, left=1)], [], 1, 1, exhausted),
        ([node(18, 23, 0)], [], 0, 0, exhausted),
        # No cycle. The two sides visit the same two wrappers separately.
        ([name, times, node(18, 49, 1)], [symbol(0)], 2, 2, exhausted),
        ([name, times, node(18, 49, 1), node(0)], [symbol(0)], 2, 2, True),
    ]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")

    def bit(value):
        return wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(value))))

    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (nodes, symbols, left, right, answer) in enumerate(cases):
            args = table(*nodes), types, table(*symbols), left % (1 << 64), right % (1 << 64)
            flag = fault if answer is exhausted else bit(answer is not bad)
            value = fault if answer in (bad, exhausted) else bit(answer)
            model = wrap("None") if answer in (bad, exhausted) else wrap("Some", wrap(str(answer)))
            for fn, want, guarded in (("Requires_3a_entry", flag, False), ("Capture_3a_tree", value, False),
                                      ("Capture_3a_tree", value, True)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn, guard=guarded)
                assert got == book.quote(want), (i, fn, guarded, got.pretty())
            book.fuel, book.nodes = fuel, size
            got = book.quote(book.invoke("Model_3a_run", args))
            assert got == book.quote(model), (i, "Model.run", got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(cases), "paired walks and results")


def controls(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    caller, callee = original.evidence["functions"]
    assert caller["root"] == root and callee["function"] == "life_is_ref"
    nodes = ir["nodes"]
    edits = []
    for fn in (root, callee["root"]):
        for row in nodes.values():
            if fn <= row["id"] < nodes[fn]["next"] and row["kind"] in (12, 19, 21):
                key = "symbol" if row["kind"] == 21 else "integer"
                edits.append((row, key, row[key] + 1))
    assert len(edits) == 66
    reject_ir(ir, root, edits, general=True)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "calls", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    req = Path(__file__).resolve().parents[1] / "examples/tables/refs/life_is_ref.json"
    assert json.loads((folder / "contracts.json").read_bytes())[1:] == json.loads(req.read_bytes())
    controls(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, receipt, [
        ("exclude left zero", "200f4200530d01", "200f4200570d01"),
        ("let the right wrapper advance left", "21102008240b0c010b", "210f2008240b0c010b"),
        ("let the left wrapper advance right", "210f2008240b0c010b", "21102008240b0c010b"),
        ("compare different name kinds", "4211520d00200a", "4212520d00200a"),
        ("reverse name symbol comparison", "280200470d002009", "280200460d002009"),
        ("change the mutable flag", "420883420051", "420483420051"),
        ("replace the first member kind", "421552047f4101", "421652047f4101"),
        ("ignore equal member symbols", "280200470b047f", "280200460b047f"),
        ("drop the left member advance", "210f200a41c00010fd", "2110200a41c00010fd"),
        ("store the right member link on the left", "21100c000b0b4100", "210f0c000b0b4100"),
    ], goal="BACKEND.runs")
