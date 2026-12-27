"""Check the entry contracts against the rows actually visited by the lifetime checker."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap


def seq(xs):
    items = wrap("Nil")
    for x in reversed(xs):
        items = wrap("Con", x, items)
    return items


def cells(*rows):
    return seq([seq(row) for row in rows])


def u32(x):
    return x % (1 << 32)


def slot(roots, parents, frames, root=0):
    return (cells(*([0] * 13 + [u32(owner), u32(link)] for owner, link in roots)),
            cells(*([0, u32(parent)] for parent in parents)),
            cells(*([0] * 39 + [start % (1 << 64), 0, base % (1 << 64)] for start, base in frames)),
            root % (1 << 64))


def slots():
    # A parent can have a different owner. Only the starting owner's
    # frame supplies the subtraction and the divisor after the walk.
    a = [(0, 0), (1, 1), (-1, 2)]
    b = [(2, 5), (1, 7)]
    yield slot(a, [-1], b), True, 3
    yield slot(a, [1, -1], b), True, 4
    yield slot(a, [1, 2, -1], b), True, 0
    yield slot(a, [1, 2, -1], b, 1), True, 1
    yield slot(a, [2, -1, -1], [(0, 5)]), True, 2
    yield slot(a, [-2], [(1, -5)]), True, 4
    yield slot(a, [-(1 << 31)], [(-9, 4)]), True, 1
    yield slot(a, [-1], [(0, 1)]), True, 0
    yield slot(a, [-1], [(0, -1)]), True, 0
    yield slot(a, [-1], [(1, -(1 << 63))]), True, (1 << 63) - 1
    yield slot(a, [-1], [(-(1 << 63), 2)]), False, None
    yield slot(a, [-1], [(0, 0)]), False, None
    yield slot([], [], []), False, None
    yield slot(a, [-1], b, -1), False, None
    yield slot(a, [-1], b, len(a)), False, None
    yield slot(a, [], b), False, None
    yield slot(a, [-1], []), False, None
    yield slot(a, [3], b), False, None
    yield slot(a, [1], b), False, None
    yield slot(a, [-1, -1, -1], b, 2), False, None
    yield slot([(0, -1)], [-1], b), False, None
    # A cycle exhausts both visit budgets before a frame is needed.
    yield slot(a, [0], []), None, None
    yield slot(a, [1, 2, 0], b), None, None


def activation(roots, sets, alts, frames, target=0):
    return (cells(*([0] * 13 + [u32(cf)] for cf in roots)),
            cells(*([u32(first)] for first in sets)),
            cells(*([u32(root), 0, 0, 0, u32(link)] for root, link in alts)),
            cells(*([0] * 6 + [active] + [0] * 24 + [counter % (1 << 64)] for active, counter in frames)),
            target % (1 << 64))


def activations():
    frames = [(1, 21), (1, -3), (0, 22)]
    roots = [0, 1, 2, -1, 3]
    yield activation([], [-1], [], []), True, 0
    yield activation([], [-(1 << 31)], [], []), True, 0
    yield activation(roots, [0], [(3, -1)], []), True, 0
    yield activation(roots, [0], [(0, -1)], frames), True, 21
    yield activation(roots, [0], [(1, -2)], frames), True, -3
    yield activation(roots, [0], [(2, -1)], frames), True, "absent"
    # Both early returns allow an unreadable successor.
    yield activation(roots, [0], [(2, 5)], frames), True, "absent"
    yield activation(roots, [0], [(0, 1), (1, 5)], frames), True, "absent"
    yield activation(roots, [0], [(0, 1), (2, 5)], frames), True, "absent"
    # Skipped frames preserve the first active frame. Two different
    # active frames and an inactive second frame both return -1 early.
    yield activation(roots, [0], [(1, 1), (3, 2), (1, -1)], frames), True, -3
    yield activation(roots, [0], [(3, 1), (0, 2), (0, -1)], frames), True, 21
    yield activation(roots, [0], [(0, 1), (1, -1)], frames), True, "absent"
    yield activation(roots, [0], [(0, 1), (2, -1)], frames), True, "absent"
    yield activation(roots, [0, 1], [(4, -1), (1, 2), (1, -1)], frames, 1), True, -3
    yield activation(roots, [0], [(0, -1)], [(1, -1)]), True, -1
    yield activation(roots, [0], [(0, -1)], [(1, -(1 << 63))]), True, -(1 << 63)
    yield activation(roots, [], [], frames), False, None
    yield activation(roots, [0], [], frames, -1), False, None
    yield activation(roots, [-1], [], frames, 1), False, None
    yield activation(roots, [0], [], frames), False, None
    yield activation(roots, [0], [(5, -1)], frames), False, None
    yield activation(roots, [0], [(-1, -1)], frames), False, None
    yield activation(roots, [0], [(4, -1)], frames), False, None
    yield activation(roots, [0], [(0, 4)], frames), False, None
    yield activation(roots, [0], [(3, 0)], frames), None, None
    yield activation(roots, [0], [(0, 1), (0, 0)], frames), None, None


def cases(book, examples):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (args, entry, answer) in enumerate(examples(), 1):
            required = fault if entry is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(entry))))
            if answer is None:
                value = fault
            elif answer == "absent":
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Limit", wrap("True"), 0))
            else:
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", answer % (1 << 64)))
            for name, expected in (("Requires_3a_entry", required), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, nodes
                env = book.invoke("Capture_3a_inputs", args)
                got = book.quote(book.invoke("Goose_3a_eval", (book.invoke(name, ()), env, wrap("Semantics_3a_Exact"))))
                want = book.quote(expected)
                assert got == want, (i, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, examples.__name__, "including missing rows, negative indices and cycles")


def changes(folder, target=False):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    other = {42: 41, 22: 21, 25: 24, 39: 40, 38: 37}
    edits = [(n, "integer", other[n["integer"]] if n["kind"] == 19 else n["integer"] + 1)
             for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == (13 if target else 4)
    reject_ir(ir, root, edits, general=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    target = record["function"] == "life_target_activation"
    changes(folder, target)
    assert "total" in record["checks"]
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), activations if target else slots)
    if target:
        reject_wasm(folder, record, [
            ("initial frame", "427f21032000", "420021032000"),
            ("end of chain", "20084100480d01", "200841004c0d01"),
            ("class frame", "41346a410410fd17", "41386a410410fd17"),
            ("active flag", "2d000045450d00", "2d000145450d00"),
            ("second frame", "20032009ac510d00", "20032009ac520d00"),
            ("next alternative", "41106a410410fd17", "410c6a410410fd17"),
            ("activation column", "4196026a410810fd17", "419e026a410810fd17"),
        ], goal="BACKEND.runs")
        return
    reject_wasm(folder, record, [
        ("owner column", "41346a410410fd17", "41386a410410fd17"),
        ("parent test", "41004e450d01", "41004a450d01"),
        ("parent link", "280200ac21030c00", "280200ad21030c00"),
        ("starting offset", "2903007d2000", "2903007c2000"),
        ("signed remainder", "20042003812204", "20042003822204"),
        ("negative correction", "20042003420053", "20042003420055"),
    ], goal="BACKEND.runs")
