"""Check the ordinary caller's entry, cache update and nested call conditions."""
import json
import sys
from pathlib import Path

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, fields, pair
from stack_scan import table
from step_entries import MINUS_ONE, outcome


KNOWN = {"cc_fixed_storage", "cc_frame_size", "cc_image_type", "cc_region_width", "cc_size_class"}
MEMO = {"cc_memo_prepare", "cc_memo_get2", "cc_memo_set2", "cc_memo_set_bool"}


def sizes():
    # A layout answer can replace the type table. The final setter
    # updates the returned row, preserving unrelated bits on a hit.
    blank = atom("EmptyRecord")
    nodes = table()
    index = 1

    def row(kind, decl, key, flags):
        return (kind, 13, 14, decl, *range(4, 24), key, flags, 29)

    head = row(9, -1, 0, 7)
    for declaration in (-1, 0):
        before = table(head, row(8, declaration, 0, 128))
        ask = pair(fields(before, nodes), pair(atom("Word", index), blank))
        for size in (0, 1, 2):
            for key in (None, 0, 1):
                flags = 0x4011 | 128
                after = table(head) if key is None else table(head, row(3, -1, key, flags))
                reply = pair(atom("Word", size), fields(after))
                values = pair(pair(ask, reply), blank)
                args = (nodes, before, index, values, *([blank] * 4))
                if declaration != -1 or size == 1 or key is None:
                    yield args, None
                    continue
                stored = (0x4011 if key == index else 0) | 64
                final = table(head, row(3, -1, index, stored))
                yield args, pair(bit(False), fields(final, nodes))


def cases():
    yield from sizes()
    # Keep a different row on either side. An empty answer table for
    # each layout helper makes any unexpected call fail.
    empty = atom("EmptyRecord")
    nodes = table((3, 5))

    def row(kind, key, flags):
        return (kind, *range(1, 24), key, flags, 17)

    left, right = row(8, 0, 128), row(2, 1, 64)
    for kind in (7, 8, 9):
        for key in (-1, 0, 1):
            for value in (0, 1, 2, 3):
                flags = 0x4011 | value << 6
                before = table(left, row(kind, key, flags), right)
                args = (nodes, before, 1, *([empty] * 5))
                if key == 1 and value:
                    yield args, pair(bit(value == 2), fields(before, nodes))
                elif kind == 8:
                    # The declaration is out of range. A stale nonzero
                    # pair must not bypass the size rank.
                    yield args, None
                else:
                    updated = (flags if key == 1 else 0) | 64
                    after = table(left, row(kind, 1, updated), right)
                    yield args, pair(bit(False), fields(after, nodes))
    for index in (1, 1 << 31, MINUS_ONE):
        yield (nodes, table(left), index, *([empty] * 5)), None


def field_cases():
    # A size-class-one reply reaches the field walk. Every helper
    # updates a different memo bit. This ties each question to the
    # record supplied by its predecessor, including the frame query.
    empty = atom("EmptyRecord")

    def node(first=-1, next_id=-1, type_id=-1, flags=0):
        data = [0] * 14
        data[1], data[4], data[6], data[10] = flags, first, next_id, type_id
        return tuple(data)

    def row(kind, size=16, key=0, flags=0):
        data = [0] * 28
        data[0], data[7], data[11], data[13] = kind, size, 2, 7
        data[24], data[25] = key, flags
        return tuple(data)

    def types(flags, size=16, key=1):
        # The struct declares its fields at node zero. The packed
        # reference at index two refers to the integer at index zero.
        return table(row(3, size), row(8, key=key, flags=flags), row(7), row(4), row(2))

    def reply(nodes, before, key, answer, after):
        ask = pair(fields(before, nodes), pair(atom("Word", key), empty))
        return pair(pair(ask, pair(answer, fields(after))), empty)

    # Type 900 is out of range. Only a pad or an unread suffix
    # can contain it. The two frame cases change the element size
    # from 16 to 21, so the final comparison needs the returned row.
    for label, chain, replies, result in [
        ("empty", [], [], False),
        ("pad only", ["pad"], [], False),
        ("scalars", [0, 4], [], False),
        ("break", [3, 900], [], False),
        ("image", [2], [True], True),
        ("skip pad", ["pad", 2], [True], True),
        ("image then scalar", [2, 0], [True], True),
        ("discard earlier success", [2, 3, 900], [True], False),
        ("storage", [2, 900], [False, False], False),
        ("width", [2, 900], [False, True, 1], False),
        ("revised frame matches", [2], [False, True, 0, 21], True),
        ("old frame matches", [2, 900], [False, True, 0, 16], False),
    ]:
        links = [node(next_id=i + 2 if i + 1 < len(chain) else -1, type_id=900 if k == "pad" else k,
                      flags=1 << 19 if k == "pad" else 0) for i, k in enumerate(chain)]
        nodes = table(node(first=1 if chain else -1), *links)
        initial = types(128, key=0)
        mask, size = 0x4001, 16
        current = types(mask)
        one = reply(nodes, initial, 1, atom("Word", 1), current)
        two = reply(nodes, initial, 1, atom("Word", 2), current)
        answers = [empty] * 4
        # In call order the slots are image, storage, width and frame.
        for i, value in enumerate(replies):
            mask |= 1 << (10 + i)
            if i == 3:
                size = 21
            revised = types(mask, size)
            answer = bit(value) if type(value) is bool else atom("Word", value)
            answers[(0, 3, 1, 2)[i]] = reply(nodes, current, 0, answer, revised)
            current = revised
        final = types(mask | (128 if result else 64), size)
        args = nodes, initial, 1
        yield label, (*args, one, *answers), (*args, two, *answers), 900 not in chain, pair(bit(result), fields(final, nodes))


def examples(book):
    recursion, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes

    def entry(label, args, allowed):
        book.fuel, book.nodes = fuel, size
        result = outcome(book, args, "Requires_3a_entry")
        assert result == book.quote(atom("Good", bit(allowed))), (label, allowed, result.pretty())

    def agree(label, args, expected, *, guarded):
        book.fuel, book.nodes = fuel, size
        wanted = book.quote(atom("Good", expected))
        model = book.quote(book.invoke("Model_3a_run", args))
        assert model == wanted, (label, model.pretty())
        for guard in ((False, True) if guarded else (False,)):
            book.fuel, book.nodes = fuel, size
            result = outcome(book, args, "Capture_3a_tree", guard=guard)
            assert result == wanted, (label, guard, result.pretty())

    try:
        sys.setrecursionlimit(max(recursion, 50000))
        admitted = 0
        for count, (args, expected) in enumerate(cases(), 1):
            entry(count, args, expected is not None)
            if expected is not None:
                agree(count, args, expected, guarded=True)
                admitted += 1
        assert (count, admitted) == (57, 31)
        print("Checked", count, "flat-image entries and", admitted, "admitted final records")

        # Class one is a source/model comparison outside the entry.
        # With class two the same query admits a well-ranked layout.
        # The rank examines every unpadded field even after a break.
        for count, (label, one, two, ranked, expected) in enumerate(field_cases(), 1):
            entry(label, one, False)
            entry(label, two, ranked)
            agree(label, one, expected, guarded=False)
        assert count == 12
        print("Compared", count, "class-one field scans outside the flat-image entry")
    finally:
        sys.setrecursionlimit(recursion)
        book.fuel, book.nodes = fuel, size


def requirements(scope):
    rules = {c["function"]: c["requires"] for c in scope["calls"]}
    assert set(rules) == KNOWN | MEMO and len(rules) == len(scope["calls"])
    root = Path(__file__).resolve().parents[1] / "examples"
    contracts = {c["function"]: c.get("contracts") for c in json.loads((root / "compiler.json").read_bytes())}
    for name, requires in rules.items():
        clauses = json.loads((root / contracts[name]).read_bytes())
        assert requires == next(c["requires"] for c in clauses if c["function"] == name)
    entry = scope["entry"]["requires"]
    assert entry[:2] == ["&&", rules["cc_memo_get2"]]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "cc_flat_relative_image" and "partial" not in receipt
    assert {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    assert set(receipt["known"]) == KNOWN
    requirements(receipt["contracts"])
    reject_body_uses(folder, 91)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    # Execution is unconditional, including the field scan past a class-one size.
    # The first execution lemma matches the complete instruction list.
    # Each edit already fails there, before the loop induction.
    reject_wasm(folder, receipt, [
        ("return true for reserved cache bits", "200341024621020c01", "200341034621020c01"),
        ("leave the cursor stale", "21050240200941c000", "21060240200941c000"),
        ("break on padding", "0d002008240b0c010b", "0d002008240b0c020b"),
        ("retain the success flag on a rejected reference", "21072008240b0c04", "21062008240b0c04"),
        ("return before the memo update", "21072008240b0c03", "22072008240b0f00"),
        ("clear the new memo bits", "2004410674722104", "2004410674712104"),
    ], goal="runs_start*")
