"""Check the bounded image guard and short-circuit dispatch on open tables."""
import json
import sys
from pathlib import Path

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from flat_entries import KNOWN as LAYOUT, MEMO
from image_owner import atom, bit, fields, pair
from stack_scan import table
from step_entries import MINUS_ONE, outcome


FLAT = "cc_flat_relative_image"
SELF = "cc_self_relative_image"
KNOWN = LAYOUT | {SELF}


def row(kind, decl, key, flags):
    data = [0] * 28
    data[0], data[3], data[24], data[25] = kind, decl, key, flags
    return tuple(data)


def answer(types, nodes, index, result, after):
    empty = atom("EmptyRecord")
    ask = pair(fields(types, nodes), pair(atom("Word", index), empty))
    reply = pair(bit(result), fields(after))
    return pair(pair(ask, reply), empty)


def sample(kind, declaration, bits, mode, *, key=1, index=1):
    empty = atom("EmptyRecord")
    nodes = table((0, 0, 0, 0, -1, *([0] * 9)))
    flags = 0x8021 | (bits << 6)
    types = table(row(3, -1, 0, 0), row(kind, declaration, key, flags), row(3, -1, 2, 128))
    # A reached self query can replace the type table or clear it.
    after = table(row(3, -1, 0, 4), row(kind, declaration, 1, 1 << 12)) if mode < 2 else table()
    reply = answer(types, nodes, index, mode == 1, after)
    args = nodes, types, index, empty, empty, reply, empty, empty, empty
    if key != 1 or index != 1 or not bits:
        return args, None
    if bits == 2:
        return args, pair(bit(True), fields(types, nodes))
    if kind == 8 and declaration != 0:
        return args, None
    return args, pair(bit(mode == 1), fields(after, nodes))


def cases():
    for kind, declaration in ((3, -1), (8, 0), (8, 77)):
        for bits in range(4):
            for mode in range(3):
                yield sample(kind, declaration, bits, mode)
    for bits in (1, 2, 3):
        yield sample(3, -1, bits, 2, key=0)
    for index in (3, 1 << 31, MINUS_ONE):
        yield sample(3, -1, 2, 1, index=index)

    # The key includes both supplied tables and the index. A missing
    # answer defaults to false and an empty type table on the self arm.
    empty = atom("EmptyRecord")
    for bits in (1, 2, 3):
        args, want = sample(3, -1, bits, 1)
        nodes, types, index = args[:3]
        stale = sample(3, -1, bits, 1, key=0)[0][1]
        default = pair(bit(False), fields(table(), nodes))
        for here, other in (
            (empty, empty),
            (answer(types, nodes, 0, True, types), empty),
            (answer(stale, nodes, index, True, types), empty),
            (answer(types, table(), index, True, types), empty),
            (empty, answer(types, nodes, index, True, types)),
        ):
            inputs = nodes, types, index, other, empty, here, empty, empty, empty
            yield inputs, want if bits == 2 else default
    # An invalid self declaration is harmless when the flat bit is true.
    args, want = sample(8, 77, 2, 0)
    yield (*args[:3], *([empty] * 6)), want


def requirements(scope):
    rules = {c["function"]: c["requires"] for c in scope["calls"]}
    assert set(rules) == KNOWN | MEMO | {FLAT} and len(rules) == len(scope["calls"])
    root = Path(__file__).resolve().parents[1] / "examples"
    owners = {r["function"]: r.get("contracts") for r in json.loads((root / "compiler.json").read_bytes())}
    for name, requires in rules.items():
        rows = json.loads((root / owners[name]).read_bytes())
        assert requires == next(r["requires"] for r in rows if r["function"] == name)
    flat = rules[FLAT]
    hit = flat[2][1]
    assert hit[0] == "!=" and hit[2] == 0
    assert scope["entry"]["requires"] == ["&&", flat[1], ["&&", hit, ["||", ["==", hit[1], 2], rules[SELF]]]]


def examples(book):
    recursion, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(recursion, 50000))
        admitted = 0
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            actual = outcome(book, args, "Requires_3a_entry")
            assert actual == book.quote(atom("Good", bit(expected is not None))), (count, actual.pretty())
            if expected is None:
                continue
            admitted += 1
            wanted = book.quote(atom("Good", expected))
            for guarded in (False, True):
                book.fuel, book.nodes = fuel, size
                result = outcome(book, args, "Capture_3a_tree", guard=guarded)
                assert result == wanted, (count, guarded, result.pretty())
            book.fuel, book.nodes = fuel, size
            model = book.quote(book.invoke("Model_3a_run", args))
            assert model == wanted, (count, model.pretty())
        assert (count, admitted) == (58, 37)
        print("Checked", count, "bounded-image entries and", admitted, "admitted final records")
    finally:
        sys.setrecursionlimit(recursion)
        book.fuel, book.nodes = fuel, size


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "cc_bounded_relative_image" and "partial" not in receipt
    assert {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    assert set(receipt["known"]) == KNOWN
    requirements(receipt["contracts"])
    reject_body_uses(folder, 8)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    # The first execution lemma matches the complete instruction list.
    # Each edit already fails there, before the loop induction.
    reject_wasm(folder, receipt, [
        ("discard a true flat result", "047f4101", "047f4100"),
        ("lose the flat memo update", "10f615", "10f015"),
        ("use the flat query again instead of the self query", "10f015", "10f615"),
        ("update the wrong row on a self miss", "200110f015", "420010f015"),
        ("test the wrong flat key", "200110f615", "420010f615"),
        ("return a stale Boolean", "21020c00", "21000c00"),
    ], goal="runs_start*")
