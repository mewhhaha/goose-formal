"""Check both ways the checker attributes a place to a pool or its component."""
import json
import sys
from pathlib import Path

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MINUS_ONE, outcome, rows


def symbol(owner=-1, component=-1, type_id=-1):
    return (3, type_id, *([0] * 10), owner, component)


def link(kind, left=-1, key=-1, *, first=-1, following=-1):
    mask = (1 << 32) - 1
    return (0, 0, kind, 0, first & mask, 0, following & mask, left & mask,
            0, 0, 0, key & mask)


def cases():
    empty = atom("EmptyRecord")
    text = rows(77, 97)

    def case(nodes, before, *, pool=0, node=0, after=None, resolved=False,
             allowed=True, answer=False, types=table(), tokens=table()):
        def fields(symbols, *, all_fields=True):
            result = atom("Field", 11, atom("Table", symbols), empty)
            if not all_fields:
                return result
            for key, value in ((5, types), (4, nodes), (3, tokens)):
                result = atom("Field", key, atom("Table", value), result)
            return atom("Field", 0, atom("View", 0, 2, text), result)

        pool, node = pool & MINUS_ONE, node & MINUS_ONE
        request = pair(fields(before), pair(atom("Word", pool), empty))
        final = before if after is None else after
        response = pair(bit(resolved), fields(final, all_fields=False))
        answers = empty if after is None else pair(pair(request, response), empty)
        args = text, tokens, nodes, types, before, pool, node, answers
        return args, allowed, pair(bit(answer), fields(final))

    for pool, node in ((-1, 0), (0, -1), (-1, -1), (9, -(1 << 63))):
        yield case(table(), table(), pool=pool, node=node)
    yield case(table(), table(), allowed=False)
    direct = table(symbol())
    good = link(17, key=0)
    yield case(table(good), direct, answer=True)
    yield case(table(good), direct, pool=1, allowed=False)
    yield case(table(link(17, 0, 1)), direct)
    yield case(table(link(17, key=-1)), direct)
    yield case(table(link(24, 0)), direct)
    yield case(table(), direct, allowed=False)
    for kind in (18, 21, 22, 23):
        yield case(table(link(kind, 1), good), direct, answer=True)
        yield case(table(link(kind, 0)), direct, allowed=False)
        yield case(table(link(kind, -1)), direct)
        yield case(table(link(kind, 2), good), direct, allowed=False)
    yield case(table(link(18, 1), link(23, 2), link(22, 3), good), direct, answer=True)

    # The resolver may replace both the pool's owner and the member
    # it names. Both comparisons use the new symbol table.
    before, after = table(symbol(3, 5)), table(symbol(7, 9))
    yield case(table(), before, after=table())
    yield case(table(), before, after=after, resolved=True, allowed=False)
    yield case(table(good), before, after=table(), resolved=True)
    yield case(table(link(21, 1, 9)), before, after=table(), resolved=True, allowed=False)
    for key in (5, 9, -1):
        for base in (link(17, key=7), link(17, key=3), link(22, key=7)):
            nodes = table(link(21, 1, key), base)
            yield case(nodes, before, after=after, resolved=True,
                       answer=key == 9 and base == link(17, key=7))
        yield case(table(link(21, -1, key)), before, after=after, resolved=True, allowed=key != 9)

    # Check the owner's type, declaration, token views and field
    # chain before relying on the resolver's answer.
    yield case(table(), table(symbol(2)), after=after, allowed=False)
    yield case(table(), table(symbol(1), symbol()), after=after)
    unresolved = table(symbol(1), symbol(type_id=0))
    yield case(table(), unresolved, after=after, allowed=False)
    ty = table((8, 0, 0, 0))
    yield case(table(), unresolved, types=ty, after=after, allowed=False)
    for end, following, allowed in ((2, -1, True), (3, -1, False), (2, 1, False), (2, 2, False)):
        nodes = table(link(11, first=1), link(21, following=following))
        yield case(nodes, unresolved, tokens=table((0, 0, end)), types=ty, after=after, allowed=allowed)


def examples(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        for count, (args, allowed, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == allowed, (count, good.pretty())
            if allowed:
                got = outcome(book, args, "Capture_3a_tree")
                want = atom("Good", expected)
                assert got == book.quote(want), (count, got.pretty(), book.quote(want).pretty())
        print("Checked", count, "storage entries and final records for check_names_storage")
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size



def check(folder):
    receipt = json.loads((folder / "receipt.json").read_text())
    assert receipt["function"] == "check_names_storage"
    assert receipt["known"] == ["check_resolve_component"]
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    source = Path(__file__).resolve().parents[1] / "examples"
    required = {rule["function"]: rule["requires"] for rule in receipt["contracts"]["calls"]}
    assert required == {
        "check_place_root": json.loads((source / "tables/place/conditions.json").read_bytes())[0]["requires"],
        "check_resolve_component": json.loads(
            (source / "checker/resolve-component/conditions.json").read_bytes())[0]["requires"],
    }
    reject_body_uses(folder, 25)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, receipt, [
        ("allow negative pools", "20014200530d00", "20014200590d00"),
        ("reject a valid node", "20024200590d01", "20024200530d01"),
        ("reverse the component owner test", "290300420053450d00", "290300420059450d00"),
        ("exclude the matching place root", "10ed03512103", "10ed03522103"),
        ("use the node as the pool", "2000200110e503", "2000200210e503"),
        ("match index expressions", "ac4215520b", "ac4216520b"),
        ("compare the member with the owner", "41e8006a4108", "41e0006a4108"),
        ("take the right side instead of the left", "41246a410410fd", "41286a410410fd"),
        ("accept a base with a different tag", "ac421151047f", "ac421152047f"),
        ("exclude the matching owner", "29030051054100", "29030052054100"),
    ], goal="runs*")
