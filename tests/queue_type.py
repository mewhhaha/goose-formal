"""Exercise cc_queue_type's entry, signed links and both uses of the copied node."""
import json

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cases, cells


def node(*, kind=20, first=1, left=1, type_id=0, symbol=0):
    return [v % (1 << 32) for v in (0, 0, kind, 0, first, 0, 0, left, 0, 0, type_id, symbol)]


def symbol(index, flags=64):
    return [0, 0, 0, 0, 0, flags, 0, 0, 0, index % (1 << 64)]


def queues():
    empty = cells()
    start = cells(node())
    yield (empty, empty, empty, 0), False, None
    yield (start, empty, empty, 1), False, None
    yield (start, empty, empty, (1 << 64) - 1), False, None
    yield (cells(node(kind=17)), empty, empty, 0), True, "absent"
    yield (cells(node(symbol=-1)), empty, empty, 0), True, "absent"
    yield (start, empty, empty, 0), False, None
    # Neither node link exists. Only builtin queue operations can reach one.
    for sym in (symbol(10, 0), symbol(-1), symbol(9), symbol(14)):
        yield (start, empty, cells(sym), 0), True, "absent"

    create = cells(symbol(10))
    yield (start, empty, create, 0), False, None
    yield (cells(node(first=-1)), empty, create, 0), True, "absent"
    yield (cells(node(), node(type_id=-2)), empty, create, 0), True, -2
    # The first link remains readable after the symbol copy. Only reached
    # references need an in-range successor, and cycles exhaust the bound.
    nodes = cells(node(left=9), node())
    for types in (empty, cells([7, 1]), cells([7, 0]), cells([7, 1], [7, 0])):
        yield (nodes, types, create, 0), False, None
    yield (nodes, cells([7, (1 << 64) - 2]), create, 0), True, -2
    yield (nodes, cells([7, 1], [7, 2], [1, 8]), create, 0), True, 2

    # Other operations use left.first and return the type id directly.
    other = cells(symbol(11))
    yield (start, empty, other, 0), False, None
    yield (cells(node(left=-(1 << 31))), empty, other, 0), True, "absent"
    yield (cells(node(), node(first=-1)), empty, other, 0), True, "absent"
    yield (cells(node(), node(first=2)), empty, other, 0), False, None
    nodes = cells(node(first=9), node(first=2), node(type_id=4))
    for index in (11, 12, 13):
        yield (nodes, empty, cells(symbol(index, 65)), 0), True, 4


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "compiled"} <= set(record["checks"])
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values()
             if n["kind"] == 12 and n["integer"] in (7, 10, 13, 20, 64)]
    assert len(edits) == 6
    reject_ir(ir, root, edits, general=True)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), queues)
    reject_wasm(folder, record, [
        ("copied first", "200841c00010fd1741186a410410fd17410410fd17280200ac",
                         "200841c00010fd1741246a410410fd17410410fd17280200ac"),
        ("copied left", "200841c00010fd1741246a410410fd17410410fd17280200ac2205",
                        "200841c00010fd1741186a410410fd17410410fd17280200ac2205"),
        ("reference kind", "290300420751", "290300420651"),
    ], goal="BACKEND.runs")
