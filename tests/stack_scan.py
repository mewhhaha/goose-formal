"""Check the two reverse walks of the checker's function stack."""
import json
from pathlib import Path
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap


def seq(xs):
    items = wrap("Nil")
    for x in reversed(xs):
        items = wrap("Con", x, items)
    return items


def table(*rows):
    return seq([seq([x % (1 << 64) for x in row]) for row in rows])


def cases(book, trusted):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    flags = 1 << 49
    program = table((0, flags, 3), (0, flags, 17), (0, flags - 1, 3), (0, flags + 5, 3))

    def bit(v):
        return wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(v))))

    entries = [
        # Empty stacks use the fallback. A negative count also skips
        # the stack, but the initial count - 1 must be representable.
        ([], -1, 0, True, -1), ([], 0, 0, True, 0), ([], 1, 0, True, -1),
        ([], 2, 0, True, 2), ([], 3, 0, True, 3), ([], 4, 0, False, None),
        ([0], 2, 1, True, 0), ([0], 2, 0, True, 2), ([0], 2, -1, True, 2),
        ([0], 2, -(1 << 63), False, None), ([], 2, -(1 << 63) + 1, True, 2),
        ([0], 3, 2, False, None), ([], 3, 1, False, None), ([], 3, (1 << 63) - 1, False, None),
        # The first match from the top wins, including over an
        # invalid fallback or an invalid stack row below it.
        ([0, 2], 3, 2, True, 2), ([0, 2], 3, 1, True, 0), ([2, 0, 1], 3, 3, True, 0),
        ([0, 1, -1, -2], 2, 4, True, 0), ([1, -1, -2], 2, 3, True, 2),
        ([1, -1], -4, 2, True, -1), ([5, 0], 4, 2, True, 0),
        ([0, 4], 0, 2, None, None), ([0, -1], 4, 2, True, 0),
        ([1, -1], 4, 2, False, None), ([3, 4], 2, 1, True, 3)]
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (stack, last, count, admitted, answer) in enumerate(entries, 1):
            condition = fault if admitted is None else bit(admitted)
            if answer is None:
                value = fault
            elif trusted:
                value = bit(answer in (0, 3))
            elif answer == -1:
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Limit", wrap("True"), 0))
            else:
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", answer))
            for name, expected in (("Requires_3a_entry", condition), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, nodes
                inputs = (program, table(*[(j,) for j in stack]), last % (1 << 64), count % (1 << 64))
                env = book.invoke("Capture_3a_inputs", inputs)
                term = book.invoke(name, ())
                got = book.quote(book.invoke("Goose_3a_eval", (term, env, wrap("Semantics_3a_Exact"))))
                want = book.quote(expected)
                assert got == want, (i, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, "stack scans, including empty stacks and skipped and reached invalid rows")

def changes(folder, trusted):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    other = {22: 21, 37: 38, 38: 37, 42: 41, 49: 51, 52: 53}
    edits = []
    for node in ir["nodes"].values():
        value = node["integer"]
        if node["kind"] == 19:
            edits.append((node, "integer", other[value]))
        elif node["kind"] == 12:
            edits.append((node, "integer", value + 1))
    assert len(edits) == (22 if trusted else 15)
    reject_ir(ir, root, edits, general=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] in ("lin_real_fn", "lin_in_trusted")
    assert record["general"] and "total" in record["checks"] and "partial" not in record
    trusted = record["function"] == "lin_in_trusted"
    if trusted:
        # The caller passes the very same program and checker into the
        # scan. Check that the proof enforces its complete entry condition.
        assert "calls" in record["checks"]
        scan = json.loads((Path(__file__).resolve().parents[1] / "examples/loops/lin_real_fn.json").read_text())
        rule, = scan
        assert record["contracts"]["calls"] == [{"index": 1, **rule}]
        assert record["contracts"]["entry"]["requires"] == rule["requires"]
    changes(folder, trusted)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), trusted)
    if trusted:
        edits = [
            ("exclude node zero", "2005420059", "2005420055"),
            ("read the wrong flags", "41086a410810fd17", "41106a410810fd17"),
            ("accept the low bit", "42808080808080800183", "42818080808080800183"),
            ("invert the mask test", "83420052", "83420051"),
        ]
    else:
        edits = [
            ("skip the top", "42017d21030240", "42027d21030240"),
            ("leave at zero", "20034200530d01", "20034200570d01"),
            ("skip node zero", "2004420059047f", "2004420055047f"),
            ("change the stack kind", "4203510541000b450d002004", "4204510541000b450d002004"),
            ("skip a row", "200342017d21030c00", "200342027d21030c00"),
            ("change the fallback kind", "4203510541000b450d002001", "4204510541000b450d002001"),
            ("return a different sentinel", "427f2102", "427e2102"),
        ]
    reject_wasm(folder, record, edits, goal="BACKEND.runs")
