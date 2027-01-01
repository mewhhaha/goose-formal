"""Check the tuple, channel, loop leaf and stage writers."""
import json
import sys
from pathlib import Path

from changes import (changed_steps, checked_rows, reject_body_uses, reject_ir,
                     reject_stale_source, reject_wasm)
from closed_terms import ClosedBook
from image_owner import atom, bit, fields, link, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MINUS_ONE, MAX_COUNT, rows, outcome


def buffer(data):
    return atom("Buffer", rows(*data), rows())


def word(x):
    return atom("Word", x & MINUS_ONE)


EMPTY = atom("EmptyRecord")
PREFIX = b"\x00s"


class Output:
    """Supply a short distinct result for each exact (prefix, number) input."""

    def __init__(self):
        self.data = PREFIX
        self.answers = EMPTY
        self.serial = 0

    def number(self, lead, value):
        key = pair(buffer(self.data + lead), pair(word(value), EMPTY))
        self.serial += 1
        self.data = bytes((0x80 + self.serial, 0))
        self.answers = pair(pair(key, buffer(self.data)), self.answers)


def check_leaf_operands(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]

    def arguments(name):
        owner, = [f for f in original.evidence["functions"] if f["function"] == name]
        symbol = nodes[owner["root"]]["symbol"]
        call, = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == symbol
                 and nodes[n["first"]]["kind"] == 21]
        index = call["first"]
        while index >= 0:
            yield nodes[index]
            index = nodes[index]["next"]

    _, _, symbol = arguments("cc_id")
    _, type_id = arguments("cc_type")
    argument, cast = arguments("cc_u64")
    signed = symbol, type_id
    assert cast["kind"] == 45 and cast["type_id"] == 9
    assert all(n["kind"] == 21 and n["type_id"] == 4 for n in signed) and cast["flags"] & 512
    # Keep both i32 reads signed and let only the explicit wrapping
    # conversion send an i64 column to the unsigned writer.
    edits = [(n, "coerced_type", 9) for n in signed] + [
        (cast, "type_id", 5),
        (argument, "next", cast["left"]),
    ]
    reject_ir(ir, root, edits, known=dict(original.order))
    # Removing ! makes this a different program with a checked conversion.
    reject_stale_source(folder, ir, root, original, [(cast, "flags", cast["flags"] & ~512)])


def leaves():
    """Feed distinct answers to the signed and unsigned writers at their exact arguments."""
    def case(index, kind, symbol, type_id, integer):
        # The input table keeps the original Node field ordinals.
        mask = (1 << 32) - 1
        node = [0] * 12
        node[0], node[2], node[10], node[11] = integer, kind, type_id & mask, symbol & mask
        nodes = table([0] * 12, node)
        output = Output()
        unsigned = EMPTY
        if kind == 17:
            output.number(b"g_s", symbol)
            signed = output.answers
        else:
            output.number(b"(g_t", type_id)
            signed, output.answers = output.answers, EMPTY
            output.number(b")UINT64_C(", integer & MINUS_ONE)
            unsigned = output.answers
            output.data += b")"
        args = nodes, rows(*PREFIX), index & MINUS_ONE, signed, unsigned
        return args, atom("Field", 0, buffer(output.data), EMPTY) if index == 1 else None

    for value in (-2147483648, -1, 0, 2147483647):
        yield case(1, 17, value, 8, 41)
        for integer in (-(1 << 63), -1, 0, 1, (1 << 63) - 1):
            yield case(1, 12, 72, value, integer)
    for index in (-1, 2):
        yield case(index, 17, 7, 42, 0)


def stages():
    def case(words, depth):
        stages = table(*[(w,) for w in words])
        output = Output()
        allowed = True
        for end in range(len(words), 0, -5):
            if words[end - 1] > depth:
                if end < 2:
                    allowed = False
                    break
                if words[end - 2] >= 0:
                    output.number(b"g_stage_regions[", words[end - 2])
                    output.data += b"]=NULL;\n"
        args = rows(*PREFIX), stages, depth & MINUS_ONE, output.answers
        result = atom("Field", 0, buffer(output.data), atom("Field", 32, atom("Table", stages), EMPTY))
        return args, result if allowed else None

    yield case([], 0)
    for mark in (-1, 0, MAX_COUNT):
        for depth in (-1, 0, 1):
            yield case([9, 8, 7, mark, 0], depth)
    yield case([1, 2, 3, 5, 6, 1, 2, 3, 4, 5, 1, 2, 3, 3, 4], 3)
    # A short prefix is safe only when each read it reaches is valid.
    for prefix in ([1], [-1], [1, 2], [1, 2, 3], [1, 2, 3, 4]):
        for rest in ([], [0, 0, 0, 12, 21]):
            yield case(prefix + rest, 0)


def targets():
    def case(serial, fields, address=7, ty=21, ordinal=2):
        channels = table(*[(111, key, run) for key, run in fields])
        output = Output()
        output.number(b"GRef g_v", serial)
        output.number(b"=0;\ng_v", serial)
        if any(key == address and run < 0 for key, run in fields):
            output.number(b"=((GRef*)g_address(g_v", address)
            output.number(b"))[", ordinal)
            output.data += b"];\n"
        else:
            output.number(b"=g_offset(g_v", address)
            output.number(b",offsetof(g_t", ty)
            output.number(b",f", ordinal)
            output.data += b"));\n"
        args = (rows(*PREFIX), serial & MINUS_ONE, channels, address & MINUS_ONE,
                ty & MINUS_ONE, ordinal & MINUS_ONE, output.answers)
        result = atom("Field", 23, atom("Table", channels), EMPTY)
        result = atom("Field", 9, word(serial + 1), result)
        result = atom("Field", 0, buffer(output.data), result)
        return args, pair(word(serial), result) if serial < MAX_COUNT else None

    for serial in (0, -1, MAX_COUNT - 1, MAX_COUNT):
        for fields in ([], [(7, -1)], [(7, 0), (8, -1)], [(8, -1), (7, -1), (7, 5)]):
            yield case(serial, fields)
    yield case(3, [(-1, -1)], -1, 0, -(1 << 63))
    yield case(1, [], -1, -(1 << 63), MAX_COUNT)


def tuples():
    # The answer map can change every type row. The first field and
    # every component kind must be read from the returned table.
    def tuple_type(first=-1):
        return (13, 0, 0, 0, first)

    def case(nodes, after, *, initial=None, index=0, width=4096,
             answer=False, allowed=True, call=True):
        before = table(tuple_type()) if initial is None else initial
        request = pair(fields(before, nodes), pair(word(index), EMPTY))
        reply = pair(word(width), fields(after))
        values = pair(pair(request, reply), EMPTY)
        expected = fields(after if call else before, nodes)
        return (nodes, before, index & MINUS_ONE, values), pair(bit(answer), expected) if allowed else None

    # A missing type or a non-tuple must not call the frame query.
    none = table()
    for key in (-1, 0, 1):
        for kind in (1, 5, 8, 9):
            yield case(none, none, initial=table((kind,)), index=key, width=4097, call=False)
    for width in (4096, 4097, -1):
        yield case(none, table(tuple_type()), width=width, answer=width == 4097)
    # A bad rank rules out the original table even on a large result.
    yield case(none, none, initial=table(tuple_type(0)), width=4097, allowed=False)
    # A large answer skips the field walk. Otherwise a lost table or
    # an invalid first field is a real fault.
    for after in (none, table(tuple_type(0))):
        yield case(none, after, width=4097, answer=True)
        yield case(none, after, width=4096, allowed=False)
    # Reach a component immediately or after two scalar fields.
    for kind in (1, 5, 8, 9, 13):
        for start in (0, 2):
            after = table(tuple_type(start), (kind,), (1,))
            nodes = table(link(1, 2), link(2, 2), link(-1, 1))
            yield case(nodes, after, answer=kind != 1)
    for component in (-1, 2, 0x80000000):
        yield case(table(link(-1, component)), table(tuple_type(0)))
    # An early match wins before a bad next link or a cycle.
    for step in (0, 1, 99):
        nodes = table(link(step, 1))
        yield case(nodes, table(tuple_type(0), (5,)), answer=True)
        yield case(nodes, table(tuple_type(0), (3,)), allowed=False)
    yield case(table(link(1, -1), link(0, -1)), table(tuple_type(0)), allowed=False)


def examples(book, name):
    cases = {"cc_emit_simple_while_leaf": leaves, "cc_stage_leave": stages,
             "cc_channel_target": targets, "cc_tuple_channels": tuples}[name]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == (expected is not None), (count, good.pretty())
            # An arbitrary answer map can return a value for a bad
            # frame rank. The rejected writer inputs all fault.
            if expected is not None or name != "cc_tuple_channels":
                got = outcome(book, args, "Capture_3a_tree")
                want = atom("Good", expected) if expected is not None else atom("Fault")
                assert got == book.quote(want), (count, got.pretty(), book.quote(want).pretty())
        print("Checked", count, "entries and final records for", name)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert "partial" not in receipt and {"total", "satisfiable", "execution"} <= receipt["checks"].keys()
    expected = {"cc_tuple_channels": ["cc_frame_size"], "cc_emit_simple_while_leaf": ["cc_number", "cc_u64"]}
    assert receipt["known"] == expected.get(name, ["cc_number"])
    if name == "cc_emit_simple_while_leaf":
        assert receipt["wasm"]["procedure"]["room"] == 96
        assert receipt["wasm"]["procedure"]["stack"] == 72
        check_leaf_operands(folder)
    calls = {
        "cc_stage_leave": {},
        "cc_emit_simple_while_leaf": {},
        "cc_channel_target": {"cc_ref_temp": "emission/field/ref-temp/conditions.json",
                              "cc_channels_place": "tables/scans/cc-channels-place/conditions.json"},
        "cc_tuple_channels": {"cc_indirect": "known/cc_indirect.json",
                              "cc_frame_size": "memo/frame_size/conditions.json"},
    }[name]
    if calls:
        assert "calls" in receipt["checks"]
        rules = {c["function"]: c["requires"] for c in receipt["contracts"]["calls"]}
        assert set(rules) == set(calls)
        parent = Path(__file__).resolve().parents[1] / "examples"
        for callee, source in calls.items():
            entries = json.loads((parent / source).read_bytes())
            assert rules[callee] == next(c["requires"] for c in entries if c["function"] == callee)

    uses = {"cc_emit_simple_while_leaf": 36, "cc_tuple_channels": 34,
            "cc_stage_leave": 26, "cc_channel_target": 65}
    reject_body_uses(folder, uses[name])
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "cc_emit_simple_while_leaf": [
            ("allow the end index", "2002200b4220885a", "2002200b42208856"),
            ("test for the wrong kind", "ac4211520d00", "ac4212520d00"),
            ("zero-extend the symbol", "280200ac210c", "280200ad210c"),
            ("zero-extend the type", "280200ac210b", "280200ad210b"),
            ("print the type as unsigned", "2004200b109514", "2004200b109614"),
            ("read flags as the integer", "290300109614", "290308109614"),
        ],
        "cc_stage_leave": [
            ("skip a one-word prefix", "200a4200570d01", "200a4201570d01"),
            ("advance by four instead of five", "200a42057d210a", "200a42047d210a"),
            ("read the mark as a depth", "200a42047c220c", "200a42037c220c"),
            ("include equal depths", "290300200255047f", "290300200259047f"),
            ("ignore mark zero", "2903004200590541", "2903004200550541"),
            ("read the depth for output", "200a42037c220d", "200a42047c220d"),
            ("write the caller depth as the mark", "2003200c109514", "20032002109514"),
        ],
        "cc_channel_target": [
            ("test the opposite address", "2903002007520d00", "2903002007510d00"),
            ("include capability zero", "2903004200590d00", "2903004200550d00"),
            ("skip every second row", "200942017c2109", "200942027c2109"),
            ("lose the successful channel match", "590d004101210b", "590d004100210b"),
            ("print the address for the channel ordinal", "28020020041095142001", "28020020021095142001"),
            ("read the address field instead of the capability", "200d411810fd1741106a", "200d411810fd1741086a"),
        ],
        "cc_tuple_channels": [
            ("recognize enums instead of tuples", "2009420d52450d00", "2009420952450d00"),
            ("skip the frame test for tuples", "200a420d510b047f", "200a4209510b047f"),
            ("include exactly 4096 bytes", "42802055054100", "42802059054100"),
            ("use unsigned frame sizes", "42802055054100", "42802056054100"),
            ("stop at the first node", "20094200530d01", "20094200570d01"),
            ("read the next link as the field type", "41c00010fd1741306a", "41c00010fd1741206a"),
            ("skip array components", "200a4205510d00", "200a4204510d00"),
            ("follow the field type as the next link", "41c00010fd1741206a", "41c00010fd1741306a"),
        ],
    }
    goal = "BACKEND.ran" if name == "cc_emit_simple_while_leaf" else "runs*"
    reject_wasm(folder, receipt, changes[name], goal=goal)
    if name == "cc_emit_simple_while_leaf":
        # The first edit changes the trap boundary. All other edits change output bytes.
        changed_steps(folder, receipt, changes[name][1:])
