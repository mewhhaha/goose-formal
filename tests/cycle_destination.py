"""Check the destination test, including the read-only walk of the assigned place."""
import json
import sys

from changes import reject_wasm
from closed_terms import ClosedBook
from node_origins import check_source
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


MASK = (1 << 64) - 1
I32 = (1 << 32) - 1
NAME, UNARY, MEMBER, INDEX, SLICE, ASSIGN = 17, 18, 21, 22, 23, 36
ARRAY, TYPE_SLICE, REF, STRUCT = 5, 6, 7, 8


def syntax(kind, left=-1, symbol=-1):
    return (0, 0, kind, 0, 0, 0, 0, left & I32, 0, 0, 0, symbol & I32)


def arguments(*, nodes=None, types=((REF, 1), (STRUCT, 0)), symbols=((0, 0),), frame=0, owner=0,
              classes=((0, I32),), base=1, root=0, source=-1, exact=True, slot=True, node=0, path=0):
    if nodes is None:
        nodes = (syntax(ASSIGN, 1), syntax(NAME, symbol=0))
    return (table(*nodes), table(*types), table(*symbols), table([0] * 13 + [frame & I32, owner & I32]),
            table(*classes), table([0] * 41 + [base]), root & I32, source & I32, wrap(str(exact)),
            wrap(str(slot)), node & MASK, path & MASK)


def cases():
    # A missing read must fail the entry test. A skipped read needs no row.
    for index in (-1, -(1 << 63)):
        yield arguments(nodes=(), node=index), True, False
        yield arguments(types=(), path=index), True, False
    yield arguments(nodes=(syntax(UNARY),), types=()), True, False
    yield arguments(types=((ARRAY, 0),), root=1), True, False
    yield arguments(node=2), False, None
    yield arguments(path=2), False, None
    for bad in (1, -1):
        yield arguments(root=bad, exact=False), False, None
        yield arguments(owner=bad), False, None
        yield arguments(owner=bad, exact=False), True, True
        yield arguments(owner=bad, source=0), True, True
    yield arguments(classes=((0, 0),), frame=2), True, True
    yield arguments(classes=((0, I32),), frame=2, slot=False), False, None
    yield arguments(frame=-1), True, False
    yield arguments(base=0, slot=False), True, True
    yield arguments(classes=((I32, I32),), base=0, slot=False), True, False
    yield arguments(nodes=(syntax(ASSIGN, 2),), slot=False), True, False

    # The helper walks only through the four place constructors.
    first = syntax(ASSIGN, 1)
    yield arguments(nodes=(syntax(ASSIGN),)), True, False
    yield arguments(nodes=(first,)), False, None
    yield arguments(nodes=(first, syntax(0, 2))), True, False
    yield arguments(nodes=(first, syntax(NAME))), True, False
    yield arguments(nodes=(first, syntax(NAME, symbol=1))), False, None
    yield arguments(nodes=(first, syntax(MEMBER, 1))), None, None
    yield arguments(nodes=(first, syntax(UNARY, 2), syntax(INDEX, 1))), None, None
    for kind in (MEMBER, INDEX, SLICE, UNARY):
        yield arguments(nodes=(first, syntax(kind, 2), syntax(NAME, 1, 0))), True, True
        yield arguments(nodes=(first, syntax(kind, 2))), False, None
    yield arguments(symbols=((0, -1),)), True, False
    yield arguments(symbols=((0, 2),)), False, None
    yield arguments(types=((STRUCT, 3),)), True, False
    yield arguments(types=((REF, -1),)), False, None
    yield arguments(types=((REF, 1),)), False, None
    for kind in (STRUCT, ARRAY, TYPE_SLICE):
        yield arguments(types=((REF, 1), (kind, 0))), True, kind == STRUCT


def closed(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes

    def result(bit):
        if bit is None:
            return wrap("Semantics_3a_Fault")
        return wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(bit))))

    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, entry, answer) in enumerate(cases(), 1):
            for fn, guard, want in (("Requires_3a_entry", False, entry), ("Capture_3a_tree", False, answer),
                                    ("Capture_3a_tree", True, answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn, guard=guard)
                assert got == book.quote(result(want)), (count, fn, guard, want, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "destination entries, reads and calls")


def check(folder):
    check_source(folder)
    closed(ClosedBook((folder / "Proof.bendtt").read_text()))
    receipt = json.loads((folder / "receipt.json").read_bytes())
    reject_wasm(folder, receipt, [
        ("skip node zero", "53047f4101", "57047f4101"),
        ("let the end node pass", "200220094220885a044041ea3c", "2002200942208856044041ea3c"),
        ("recognize a different statement", "4224520b", "4223520b"),
        ("skip path zero", "530b047f", "570b047f"),
        ("let the end path pass", "200420094220885a", "2004200942208856"),
        ("reverse the array exclusion", "4205510b", "4205520b"),
        ("read the first missing root", "5a044041eb3c", "56044041eb3c"),
        ("reject an inexact root", "4101052003", "4100052003"),
        ("treat a zero source as absent", "4e0b047f4101052001", "4a0b047f4101052001"),
        ("read the first missing class root", "5a044041ec3c", "56044041ec3c"),
        ("treat parent zero as absent", "4e0b047f4101052007", "4a0b047f4101052007"),
        ("skip the base test on frame zero", "4e047f2001", "4a047f2001"),
        ("ignore a missing class index", "5a044041ed3c108418000b2009a7200aa741d000", "56044041ed3c108418000b2009a7200aa741d000"),
        ("ignore a missing class frame", "5a044041ed3c108418000b2009a7200aa741c005", "56044041ed3c108418000b2009a7200aa741c005"),
        ("exclude the class base", "29030059", "29030055"),
        ("lose the early success", "41012105", "41002105"),
        ("test exactness instead of slot reads", "10fd174119", "10fd174118"),
        ("skip lookup on frame zero", "4e0d010b", "4a0d010b"),
        ("accept a missing assignment node", "5a044041ef3c", "56044041ef3c"),
        ("resolve the next link instead of the left operand", "10fd174124", "10fd174120"),
        ("discard symbol zero", "590d004100", "550d004100"),
        ("ignore a missing target symbol", "5a044041f13c", "56044041f13c"),
        ("discard type zero", "59047f2000", "55047f2000"),
        ("ignore a missing target type", "5a044041f23c", "56044041f23c"),
        ("reverse the reference test", "51054100", "52054100"),
        ("let the first element lookup miss",
         "5a044041f33c108418000b200ba72009a741b4016c6a41b40110fd1741086a410810fd17410810fd17290300220b",
         "56044041f33c108418000b200ba72009a741b4016c6a41b40110fd1741086a410810fd17410810fd17290300220b"),
        ("ignore a missing element kind", "220b200a4220885a", "220b200a42208856"),
        ("accept only an array element", "42055205", "42055105"),
        ("let the second element lookup miss",
         "5a044041f33c108418000b200ba72009a741b4016c6a41b40110fd1741086a410810fd17410810fd172903002209",
         "56044041f33c108418000b200ba72009a741b4016c6a41b40110fd1741086a410810fd17410810fd172903002209"),
        ("ignore the last element bound", "2209200a4220885a", "2209200a42208856"),
        ("accept only a slice element", "42065205", "42065105"),
    ], goal="BACKEND.runs")
