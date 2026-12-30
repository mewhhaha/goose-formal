"""Check entry conditions and exact source outcomes in the exported proof."""
import json
import sys

from closed_terms import ClosedBook
from proof_terms import wrap


MINUS_ONE = (1 << 64) - 1
MAX_COUNT = (1 << 63) - 1


def rows(*items):
    result = wrap("Nil")
    for item in reversed(items):
        result = wrap("Con", item, result)
    return result


def cases(name):
    if name == "check_note_literal_use":
        # Stop on the first or the last match, or scan the whole table
        # when only one field at a time agrees. Both fields are i64.
        table = rows(rows(3, 5), rows(MINUS_ONE, MAX_COUNT), rows(3, 7))
        yield (rows(), 0, MINUS_ONE), True, True
        for symbol, ty in ((3, 5), (3, 7), (MINUS_ONE, MAX_COUNT), (3, MAX_COUNT),
                           (MINUS_ONE, 7), (MAX_COUNT, MINUS_ONE)):
            yield (table, symbol, ty), True, True
    elif name == "warn":
        def args(index, start, *warnings, source=0, origin=0):
            token = rows(0, start, 2, 0, 0, 0, source)
            return rows(10), rows(65), rows(rows(0, 0, origin)), rows(token), rows(*warnings), index, rows(65)

        # A two-byte range runs past the only message byte. The location
        # switches from (0,1) to (0,0) on either side of the token table.
        bad = rows(0, 1, 0, 0, 0, 0, 2, 0)
        zero = rows(0, 0, 0, 0, 0, 0, 2, 0)
        match = rows(0, 1, 0, 0, 0, 0, 1, 0)
        yield args(0, 1, bad), False, False
        yield args(0, 1, zero), True, True
        yield args(0, 1, match), True, True
        # The sufficient condition checks rows beyond an early match.
        yield args(0, 1, match, bad), False, True
        for index in (MINUS_ONE, 1):
            yield args(index, 1, bad), True, True
            yield args(index, 1, zero), False, False
        # Only an in-range source reads the text. A negative start skips it.
        yield args(0, 2), False, False
        yield args(0, 1, origin=MINUS_ONE), False, False
        yield args(0, 2, source=1), True, True
        yield args(0, 1 << 31), True, True
    elif name == "life_fp_map_clear":
        keys = rows(rows(17), rows(23))
        bad = (1 << 32) - 1
        # A nonpositive count skips the loop. A repeat is a valid second store.
        yield (rows(), rows(), 0, MAX_COUNT), True, True
        yield (rows(), rows(rows(bad)), MINUS_ONE, 7), True, True
        for touched in ((0,), (1,), (1, 0), (0, 0)):
            yield (keys, rows(*(rows(i) for i in touched)), len(touched), 0), True, True
        # Only the used prefix has to name valid keys.
        for invalid in (2, bad, 1 << 31):
            touched = rows(rows(0), rows(invalid))
            yield (keys, touched, 1, MINUS_ONE), True, True
            yield (keys, touched, 2, 1), False, False
        # The predicate itself faults when the prefix exceeds the touched table.
        yield (keys, rows(), 1, 7), None, False
        yield (keys, rows(rows(1)), MAX_COUNT, 7), None, False
    elif name == "cg_abort_helper":
        table = rows(rows(3, 5), rows(3, 7), rows(4, 5))
        yield (rows(), MAX_COUNT, 0, 0), True, True
        yield (rows(), MINUS_ONE, 0, 0), False, True
        # A match at either end or a miss exactly at the signed limit.
        for address, length in ((3, 5), (4, 5), (4, 7)):
            yield (table, MAX_COUNT - 3, address, length), True, True
        # A match can still fit even when the next insertion would not.
        yield (table, MAX_COUNT - 2, 4, 5), False, True
        yield (table, MAX_COUNT - 2, 4, 7), False, False
        yield (table, MAX_COUNT, 3, 7), False, False
    elif name == "ws_pack":
        # A local already exists. The new slot is params + 1 and the
        # second recording uses that same slot after emitting more bytes.
        for wide in (False, True):
            for record in (False, True):
                start = (rows(), wrap(str(record)), rows(65), rows(rows(126)))
                for params in (0, MINUS_ONE, (1 << 31) - 2, (1 << 64) - (1 << 31) - 1):
                    yield (*start, params, wrap(str(wide))), True, True
                # The sum still fits i64, but cannot go in the event.
                for params in ((1 << 31) - 1, (1 << 64) - (1 << 31) - 2):
                    yield (*start, params, wrap(str(wide))), False, not (record and wide)
                # The addition fails before the event on the wide path.
                yield (*start, MAX_COUNT, wrap(str(wide))), False, not wide
    elif name == "cg_mark_regions":
        # With one old local, the mark uses params + 1 and the dynamic
        # heap uses params + 2. Recording narrows each slot to i32.
        for wide in (False, True):
            for dynamic in (False, True):
                for record in (False, True):
                    start = (rows(), wrap(str(record)), rows(65), rows(rows(126)))
                    flags = wrap(str(wide)), wrap(str(dynamic))
                    for params in (0, MINUS_ONE, (1 << 31) - 3, (1 << 64) - (1 << 31) - 1):
                        yield (*start, params, *flags), True, True
                    # The second slot alone fails the signed conversion.
                    yield (*start, (1 << 31) - 2, *flags), False, not (record and dynamic)
                    for params in ((1 << 31) - 1, (1 << 64) - (1 << 31) - 2):
                        yield (*start, params, *flags), False, not record
                    # The first addition succeeds but the second overflows.
                    yield (*start, MAX_COUNT - 1, *flags), False, not (record or dynamic)
                    yield (*start, MAX_COUNT, *flags), False, False
    elif name == "cc_run_skip":
        empty = wrap("Semantics_3a_EmptyRecord")
        types = rows(rows(17), rows(23))
        for table, index, allowed in ((rows(), 0, False), (types, MINUS_ONE, False),
                                      (types, 0, True), (types, 1, True), (types, 2, False)):
            yield (table, rows(65), index, empty), allowed, allowed
    elif name == "cc_run_writer":
        # The second increment is in cc_ref_temp.
        for serial in (0, MINUS_ONE, MAX_COUNT - 2, MAX_COUNT - 1, MAX_COUNT):
            valid = serial not in (MAX_COUNT - 1, MAX_COUNT)
            yield (rows(65), serial, 1, wrap("Semantics_3a_EmptyRecord")), valid, valid
    elif name == "cc_image_padding":
        # An empty or negative run does not consume a serial number.
        for serial in (0, MAX_COUNT - 1, MAX_COUNT):
            for size in (MINUS_ONE, 0, 1, 16):
                valid = size in (MINUS_ONE, 0) or serial != MAX_COUNT
                yield (rows(65), serial, 1, size, wrap("Semantics_3a_EmptyRecord")), valid, valid
    elif name == "cg_emit_in_span":
        # The signed span need only fit when the two endpoints differ.
        empty = wrap("Semantics_3a_EmptyRecord")
        start = (rows(), wrap("True"), rows(127), 0, 0)
        for low, high, valid in ((0, 0, True), (MAX_COUNT, MAX_COUNT, True), (0, MAX_COUNT, True),
                                 (MINUS_ONE, 0, True), (MINUS_ONE, MAX_COUNT, False),
                                 (1, 1 << 63, False), (0, 1 << 63, True)):
            yield (*start, low, high, empty, empty), valid, valid
        # The answer list models a callee independently of its entry check.
        for slot in ((1 << 31) - 1, 1 << 31, (1 << 64) - (1 << 31)):
            yield (rows(), wrap("False"), rows(), slot, 0, 0, 0, empty, empty), slot != 1 << 31, True
    elif name == "cg_forward_span":
        # A skipped helper never records an event. With the helper present,
        # all three operands may enter the signed 32-bit event fields.
        start = (0, rows(), wrap("True"), rows(127), 0)
        yield (*start, 0, 127, 128), True, True
        yield (*start, (1 << 31) - 1, (1 << 64) - (1 << 31), 0), True, True
        for i in range(3):
            values = [0, 1, 2]
            values[i] = 1 << 31
            yield (*start, *values), False, False
        yield (MINUS_ONE, *start[1:], 0, 1 << 31, 0), False, True
    elif name in ("cg_sp_slot_addr", "cg_sp_load64"):
        # Both local reads can be logged. The signed constant for the
        # offset comes after them and never enters a recorded operand.
        for wide in (wrap("True"), wrap("False")):
            start = (rows(), wrap("True"), rows(127), 0)
            for off in (0, 1, MINUS_ONE, MAX_COUNT):
                yield (*start, 0, 128, off, wide), True, True
            yield (*start, (1 << 31) - 1, (1 << 64) - (1 << 31), 0, wide), True, True
            yield (*start, 1 << 31, 0, 0, wide), False, False
            yield (*start, 0, 1 << 31, 0, wide), False, False
            yield (rows(), wrap("False"), rows(), 0, 1 << 31, 0, 0, wide), False, True
    elif name == "cg_canonical_address":
        # The signed encoder always has its own ten-byte scratch area.
        # Both outcomes of the publication test accept every byte count.
        for wide in (wrap("True"), wrap("False")):
            for omit, helper, number in ((False, 0, MAX_COUNT), (True, 1, 128),
                                         (False, MINUS_ONE, 1), (False, 0, 0), (False, 127, MINUS_ONE)):
                yield (wrap(str(omit)), helper, rows(65), number, wide), True, True
    elif name == "opt_watch_dependency":
        head = rows(rows(0))
        watch = rows(rows(3, MINUS_ONE))
        # A new head, a repeated summary and a distinct summary.
        yield (rows(rows(MINUS_ONE)), rows(), 0, 3), True, True
        yield (head, watch, 0, 3), True, True
        yield (head, watch, 0, 4), True, True
        # A missing head row or an out-of-range nonnegative link.
        yield (head, watch, 1, 3), False, False
        yield (head, watch, MINUS_ONE, 3), False, False
        yield (rows(rows(1)), watch, 0, 3), False, False
    elif name == "check_push_type_chain":
        yield (rows(), MINUS_ONE, 0), True, True
        yield (rows(rows(1, MINUS_ONE)), 0, 2), True, True
    else:
        # TypeBinding and CheckInterval have three and five scalar
        # arguments respectively, followed by a flag.
        fields = 3 if name == "check_binding_push" else 5
        table = rows(rows(*([0] * (fields + 1))))
        value = (*range(fields), wrap("True"))
        yield (rows(), 0, MINUS_ONE, 0, *value), True, True
        yield (table, 0, 0, MAX_COUNT - 1, *value), True, True
        yield (table, 0, 0, MAX_COUNT, *value), False, False
        # The new row exists by the time the source writes the link.
        # A self-link can succeed but isn't a link to a previous row.
        yield (table, 0, 1, 1, *value), False, True
        yield (table, 0, 2, 1, *value), False, False


def width_cases(name, folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    rule, = receipt["contracts"]["calls"]
    assert rule["function"] == "cc_region_width" and rule["requires"][0] == "ranked-region"
    assert receipt["contracts"]["entry"]["requires"][:2] == ["&&", rule["requires"]]
    capture = json.loads((folder / "capture.json").read_bytes())
    roots = {f["root"]: f["function"] for f in capture["functions"] if "known" in f}
    order = [roots[root] for root, _, _ in capture["known"]]
    assert order.count("cc_region_width") == 1

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    empty = atom("EmptyRecord")

    def program(nodes, types):
        return atom("Field", 4, atom("Table", nodes), atom("Field", 5, atom("Table", types), empty))

    def inputs(width, serial=0, key=0, stale=False, nodes=None, types=None):
        nodes, types = nodes or rows(), types or rows()
        record = program(rows(rows()) if stale else nodes, types)
        question = atom("Pair", record, atom("Pair", atom("Word", key), empty))
        response = atom("Pair", atom("Word", width), record)
        answers = atom("Pair", atom("Pair", question, response), empty)
        lists = tuple(answers if callee == "cc_region_width" else empty for callee in order)
        if name == "cc_transfer_width":
            return nodes, types, 0, *lists
        return nodes, types, rows(65), wrap("False"), serial, 0, 1, 2, *lists

    # A tuple's first node must exist unless it is the negative sentinel.
    # An arbitrary answer can still let the source finish when the rank fails.
    for first in (0, MINUS_ONE):
        yield inputs(0, types=rows(rows(13, 0, 0, 0, first))), first == MINUS_ONE, True

    # A direct hit admits INT32_MIN. A cold tuple must cover the
    # magnitude of a cached child in its signed 32-bit budget.
    def hit(index, raw):
        return rows(3, *([0] * 23), index, 1 << 20, 0, raw)

    yield inputs(0, types=rows(hit(0, 1 << 31))), True, True
    link = rows(rows(*([0] * 6), (1 << 32) - 1, 0, 0, 0, 1))
    for raw in ((1 << 31) - 1, 1 << 31):
        types = rows(rows(13, 0, 0, 0, 0), hit(1, raw))
        yield inputs(0, nodes=link, types=types), raw < 1 << 31, True

    if name == "cc_transfer_width":
        for width in (0, 1, MAX_COUNT - 1, MAX_COUNT, MINUS_ONE):
            yield inputs(width), width != MAX_COUNT, width != MAX_COUNT
        bad = MAX_COUNT
    else:
        for serial in (MAX_COUNT - 1, MAX_COUNT):
            for width in (0, 1, MINUS_ONE):
                allowed = width == 0 or serial != MAX_COUNT
                yield inputs(width, serial), allowed, allowed
        bad = 1
    # Replies for a different type or table leave the default width zero.
    yield inputs(bad, MAX_COUNT, key=1), True, True
    yield inputs(bad, MAX_COUNT, stale=True), True, True


def frame_cases(book, folder):
    """Check the caller rank, the signed threshold and the changed type table."""
    from changes import reject_wasm

    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    rule, = receipt["contracts"]["calls"]
    assert rule["function"] == "cc_frame_size" and rule["requires"][0] == "ranked-frame"
    assert receipt["contracts"]["entry"]["requires"][3][2] == rule["requires"]

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    empty = atom("EmptyRecord")
    nodes = rows()
    changed = rows(rows(7))
    fuel, limit = book.fuel, book.nodes

    def program(types):
        return atom("Field", 4, atom("Table", nodes), atom("Field", 5, atom("Table", types), empty))

    def trial(types, width, allowed, answer, final, index=0, key=0):
        book.fuel, book.nodes = fuel, limit
        request = atom("Pair", program(types), atom("Pair", atom("Word", key), empty))
        reply = atom("Pair", atom("Word", width), program(changed))
        answers = atom("Pair", atom("Pair", request, reply), empty)
        args = nodes, types, index, answers
        gate = outcome(book, args, "Requires_3a_entry")
        assert gate.pretty() == f"S.Good{{S.Bit{{{allowed}{{}}}}}}", (types, gate.pretty())
        got = outcome(book, args, "Capture_3a_tree")
        want = atom("Good", atom("Pair", atom("Bit", wrap(str(answer))), program(final)))
        assert got == book.quote(want), (types, width, got.pretty())

    # Missing and scalar keys skip the frame call. Even a matching
    # positive answer must leave their table untouched.
    scalar = rows(rows(3, 0, 0, 0, 0, 0, 0, MAX_COUNT))
    for index in (MINUS_ONE, 0, 1):
        trial(scalar, 4097, True, False, scalar, index, index)

    def array(size):
        return rows(rows(5, 0, 0, 0, 0, 0, 0, size, 0, 1))

    for width in (4096, 4097, MINUS_ONE):
        trial(array(8), width, True, width == 4097, changed)
    # A reply for another type defaults to zero and an empty type table.
    trial(array(8), 4097, True, False, rows(), key=1)
    # The rank bounds the magnitude of the signed sum, including 32 bytes
    # of overhead. A shaped answer by itself cannot justify the call.
    for overhead in (32, 31):
        trial(array(MAX_COUNT - overhead), 4097, overhead == 32, True, changed)
    # A cached minimum i64 also has magnitude one too large.
    for size in (MAX_COUNT, 1 << 63):
        cached = rows(rows(5, *([0] * 8), 1, *([0] * 15), 1 << 21, size))
        trial(cached, 4097, size == MAX_COUNT, True, changed)
    for kind in (8, 9):
        trial(rows(rows(kind, 0, 0, 0)), 4097, False, True, changed)
    for first in (MINUS_ONE, 0):
        trial(rows(rows(13, 0, 0, 0, first)), 4097, first == MINUS_ONE, True, changed)

    reject_wasm(folder, receipt, [
        ("include a frame of exactly 4096", "42802055", "42802059"),
        ("unsigned frame size", "42802055", "42802056"),
        ("replace the struct kind", "2006420851", "2006420751"),
    ], goal="BACKEND.compiled")


def helper_trials(book, order):
    calls = ("cc_image_type", "cc_self_run", "cc_relative_tail_struct", "cc_frame_size", "cc_relative_fields")
    assert sorted(order) == sorted(calls)

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    blank, nodes = atom("EmptyRecord"), rows()
    fuel, limit = book.fuel, book.nodes

    def program(types):
        return atom("Field", 4, atom("Table", nodes), atom("Field", 5, atom("Table", types), blank))

    def trial(types, replies, allowed, answer, index=0):
        book.fuel, book.nodes = fuel, limit
        given, state = {}, program(types)
        for call, (value, changed) in zip(calls, replies):
            extra = atom("Pair", atom("Bit", wrap("True")), blank) if call == "cc_relative_fields" else blank
            query = atom("Pair", state, atom("Pair", atom("Word", index), extra))
            result = atom("Word", value) if call == "cc_frame_size" else atom("Bit", wrap(str(value)))
            state = program(changed)
            given[call] = atom("Pair", atom("Pair", query, atom("Pair", result, state)), blank)
        args = nodes, types, index, *(given.get(name, blank) for name in order)
        gate = outcome(book, args, "Requires_3a_entry")
        assert gate.pretty() == f"S.Good{{S.Bit{{{allowed}{{}}}}}}", (replies, gate.pretty())
        got = outcome(book, args, "Capture_3a_tree")
        want = atom("Good", atom("Pair", atom("Bit", wrap(str(answer))), state))
        assert got == book.quote(want), (replies, got.pretty())
        # Replay the guarded tree independently. A later rank may fail
        # after an earlier answer replaces a well-formed table.
        book.fuel, book.nodes = fuel, limit
        checked = outcome(book, args, "Capture_3a_tree", guard=True)
        assert checked == book.quote(want if allowed else atom("Fault")), (replies, checked.pretty())

    scalar, ref = rows(rows(3)), rows(rows(7))
    array = rows(rows(5, 0, 0, 0, 0, 0, 0, 8, 0, 1))
    bad = rows(rows(8, 0, 0, 0))  # There is no node for declaration zero.
    grow = rows(rows(5, 1, 0, 0, 0, 0, 0, 8, 0, 3), rows(8, 0, 0, 0))
    trial(bad, [(True, ref)], False, False)
    # An empty returned table is fine for an image hit. On a miss
    # the self-run query must be able to read a nonnegative key.
    trial(scalar, [(True, rows())], True, False)
    trial(rows(), [(False, rows()), (True, ref)], False, False)
    trial(scalar, [(False, rows()), (True, ref)], False, False)
    trial(scalar, [(False, rows()), (True, ref)], True, False, MINUS_ONE)
    trial(scalar, [(False, grow), (True, ref)], False, False)
    trial(scalar, [(False, array), (True, bad)], True, False)
    trial(scalar, [(False, array), (False, bad), (True, ref)], False, False)
    trial(scalar, [(False, array), (False, ref), (True, bad)], True, False)
    prefix = [(False, array), (False, ref)]
    trial(scalar, [*prefix, (False, scalar)], True, False)
    trial(scalar, [*prefix, (False, bad), (4097, ref)], False, True)
    # The frame sees an array. A small frame reaches the last call
    # even if its answer replaced that array by a scalar.
    prefix.append((False, array))
    trial(scalar, [*prefix, (4097, bad)], True, True)
    trial(scalar, [*prefix, (4096, bad), (True, ref)], False, True)
    trial(scalar, [*prefix, (4096, scalar), (True, ref)], True, True)
    trial(scalar, [*prefix, (MINUS_ONE, scalar), (False, ref)], True, False)


def helper_cases(book, folder):
    """Each known answer can change the input of the next reached call."""
    from pathlib import Path
    from changes import reject_wasm
    from tools.check_calls import canonical

    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    capture = json.loads((folder / "capture.json").read_bytes())
    roots = {f["root"]: f["function"] for f in capture["functions"] if "known" in f}
    order = [roots[root] for root, _, _ in capture["known"]]
    # The frame query is known, but cc_indirect itself is inlined.
    # Its own entry still has to hold at the intermediate call site.
    rules = {rule["function"]: rule["requires"] for rule in receipt["contracts"]["calls"]}
    assert set(rules) == {*order, "cc_indirect"}
    examples = Path(__file__).resolve().parents[1] / "examples"
    for name, condition in rules.items():
        path = "known/cc_indirect.json" if name == "cc_indirect" else f"memo/{name[3:]}/conditions.json"
        entry = json.loads((examples / path).read_bytes())[0]
        assert entry["function"] == name and canonical(entry["requires"]) == canonical(condition)
    helper_trials(book, order)

    reject_wasm(folder, receipt, [
        ("ignore an image hit", "10ee150d00", "10ee150d01"),
        ("ignore a self run", "10f1150d00", "10f1150d01"),
        ("stop on a tail miss", "109716450d01", "109716450d00"),
        ("include a frame of exactly 4096", "42802055", "42802059"),
        ("skip the tuple on the last call", "2009420d51", "2009420c51"),
        ("clear the self-only flag", "4101109116", "4100109116"),
    ], goal="BACKEND.compiled")


def outcome(book, args, function, *, guard=False):
    env = book.invoke("Capture_3a_inputs", args)
    expr = book.invoke(function, ())
    if guard:
        expr = book.invoke("Contracts_3a_enforce", (expr, book.invoke("Requires_3a_rules", ())))
    return book.quote(book.invoke("Goose_3a_eval", (expr, env, wrap("Semantics_3a_Exact"))))


def pointer(book):
    # The long path calls wb_u on the output including its opcode.
    # Supply the answer for precisely that buffer and that operand.
    def pair(a, b):
        return wrap("Semantics_3a_Pair", a, b)

    def buffer(*data):
        return wrap("Semantics_3a_Buffer", rows(*data), rows())

    empty = wrap("Semantics_3a_EmptyRecord")
    for x in (MINUS_ONE, 1 << 63, 0, 1, 126, 127, 128, 255, 256, 16383, 16384, 65535, MAX_COUNT):
        for prefix in ((), (99, 7)):
            output = list(prefix)
            if x <= MAX_COUNT:
                output.append(16)
                n = x
                while n >= 128:
                    output.append(128 | (n & 127))
                    n >>= 7
                output.append(n)
            question = pair(buffer(*prefix, 16), pair(wrap("Semantics_3a_Word", x), empty))
            answer = pair(pair(question, buffer(*output)), empty)
            args = x, rows(*prefix), answer if 16384 <= x <= MAX_COUNT else empty
            got = outcome(book, args, "Capture_3a_tree")
            expected = wrap("Semantics_3a_Good", wrap("Semantics_3a_Field", 2, buffer(*output), empty))
            assert got == book.quote(expected), (x, prefix, got.pretty())
            if 16384 <= x <= MAX_COUNT:
                # Missing the opcode in the linked request cannot justify
                # what the writer returns, even if the answer bytes match.
                wrong = pair(buffer(*prefix), pair(wrap("Semantics_3a_Word", x), empty))
                stale = pair(pair(wrong, buffer(*output)), empty)
                got = outcome(book, (x, rows(*prefix), stale), "Capture_3a_tree")
                # A missed S.recall has the empty buffer for its shape.
                miss = wrap("Semantics_3a_Good", wrap("Semantics_3a_Field", 2, buffer(), empty))
                assert got == book.quote(miss), (x, prefix, got.pretty())


def mutable_arrays(book, folder, fuel, nodes):
    """The callee can change four used prefixes, but none of the generations."""
    from changes import reject_wasm

    receipt = json.loads((folder / "receipt.json").read_bytes())
    rule, = receipt["contracts"]["calls"]
    assert rule["function"] == "opt_kill_mutable_arrays_only"
    assert {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    empty = atom("EmptyRecord")

    def record(values):
        fields = empty
        for key, x in reversed(list(zip((0, 2, 3, 4, 13, 15, 16, 17, 26, 27, 28, 29), values))):
            fields = atom("Field", key, atom("Table" if key < 5 else "Word", x), fields)
        return fields

    def test(tables, counts, generations, allowed, after=None):
        before = (*tables, *counts)
        question = atom("Pair", record(before), empty)
        replies = atom("Pair", atom("Pair", question, record(after or before)), empty)
        args = *before, *generations, replies
        book.fuel, book.nodes = fuel, nodes
        entry = outcome(book, args, "Requires_3a_entry")
        assert entry == book.quote(atom("Good", atom("Bit", wrap(str(allowed))))), args
        if allowed:
            book.fuel, book.nodes = fuel, nodes
            got = outcome(book, args, "Capture_3a_tree")
            final = record([*(after or before), *((v + 1) & MINUS_ONE for v in generations)])
            assert got == book.quote(atom("Good", final)), got.pretty()

    zero = [0] * 4
    generations = [MINUS_ONE, 1 << 63, MAX_COUNT - 1, 21]
    test([rows()] * 4, zero, generations, True)
    # Supply different answers for the four tables. An unused suffix
    # stays present even when the answer carries a zero count.
    elements = [(rows(i, *([0] * n)), rows(i + 10, *([0] * n)))
                for i, n in enumerate((6, 5, 3, 7))]
    tables = [rows(first, last) for first, last in elements]
    updated = [rows(last, last) for _, last in elements]
    test(tables, [2] * 4, generations, True, (*updated, 1, 0, 1, 1))
    for i in range(4):
        test(tables, zero, [*generations[:i], MAX_COUNT, *generations[i + 1:]], False)
        for bad in (MINUS_ONE, 3):
            test(tables, [*zero[:i], bad, *zero[i + 1:]], generations, False)

    reject_wasm(folder, receipt, [
        ("change the general generation", "41b4016a", "419c016a"),
        ("change the arrays generation", "419c016a", "41a4016a"),
        ("change the references generation", "41a4016a", "41ac016a"),
        ("change the growth generation", "41ac016a", "41b4016a"),
    ], goal="ran")


def vector_memory(book, folder, fuel, nodes):
    """Each of the three calls asks about the buffer left by the preceding one."""
    from changes import reject_wasm

    receipt = json.loads((folder / "receipt.json").read_bytes())
    plan = receipt["wasm"]["procedure"]
    assert receipt["known"] == ["wb_u"] and "total" in receipt["checks"]
    assert plan["room"] == 31 and plan["plan"].count("W.LendAnswer{10n,") == 3

    def pair(a, b):
        return wrap("Semantics_3a_Pair", a, b)

    def buffer(data):
        return wrap("Semantics_3a_Buffer", rows(*data), rows())

    empty = wrap("Semantics_3a_EmptyRecord")
    for prefix in ((), (3, 5)):
        for opcode, offset, first, last in (
            (0, 0, (0,), (0,)),
            (127, 128, (127,), (128, 1)),
            (16384, MINUS_ONE, (128, 128, 1), (255,) * 9 + (1,)),
            (1 << 63, 16383, (128,) * 9 + (1,), (255, 127)),
        ):
            start = prefix + (0xfd,)
            # Ask about the buffer before the preceding write. When the
            # operands coincide, change the prefix instead to avoid giving
            # two different answers to the very same question.
            for stale in (None, 0, 1, 2):
                data = start
                previous = prefix
                replies = empty
                for i, (n, digits) in enumerate(((opcode, first), (0, (0,)), (offset, last))):
                    wrong = previous if opcode and offset else prefix + (0xfc,)
                    key = buffer(wrong if stale == i else data)
                    question = pair(key, pair(wrap("Semantics_3a_Word", n), empty))
                    previous = data
                    data += digits
                    replies = pair(pair(question, buffer(data)), replies)
                book.fuel, book.nodes = fuel, nodes
                got = outcome(book, (rows(*prefix), opcode, offset, replies), "Capture_3a_tree")
                want = buffer(data if stale is None else ())
                expected = wrap("Semantics_3a_Good", wrap("Semantics_3a_Field", 2, want, empty))
                assert got == book.quote(expected), (opcode, offset, prefix, stale, got.pretty())
    reject_wasm(folder, receipt, [
        ("change the vector prefix", "41fd012104", "41fc012104"),
        ("use the offset as the opcode", "200110c913", "200210c913"),
        ("use nonzero alignment", "420010c913", "420110c913"),
        ("reuse the opcode", "200210c913", "200110c913"),
    ], goal="BACKEND.ran")


def extension_lines(book, fuel, nodes):
    """Only the low word of the token decides whether to append."""
    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    top = 1 << 32
    table = [rows(4, 2, 1), rows(top - 1, 0, 0), rows(4, 5, 6)]
    for data, tok, final in (
        ([], top + 4, [rows(4, 7, top - 1)]),
        (table, top + 4, table),
        (table, MINUS_ONE, table),
        (table, 2, [*table, rows(2, 7, top - 1)]),
    ):
        args = rows(*data), tok, top + 7, MINUS_ONE
        book.fuel, book.nodes = fuel, nodes
        entry = outcome(book, args, "Requires_3a_entry")
        assert entry == book.quote(atom("Good", atom("Bit", wrap("True")))), args
        book.fuel, book.nodes = fuel, nodes
        got = outcome(book, args, "Capture_3a_tree")
        want = atom("Field", 280, atom("Table", rows(*final)), atom("EmptyRecord"))
        assert got == book.quote(atom("Good", want)), args


def set_refs(book, fuel, nodes):
    """Compare every field before and after the dirty-list call, including at the signed limits."""
    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    def trial(*, changed=True, discovery=False, global_key=True, parameter=True, invalid=None):
        top = MAX_COUNT - 1
        negative = (1 << 32) - 1
        old = 4 if changed else negative
        frame = negative if invalid == "frame" else 0
        refs = 1 << 31 if invalid == "cast" else MINUS_ONE
        index = 1 if invalid == "cell" else 0
        keys = rows(rows(0, 0, 0, 0, 0, int(global_key))) if changed and invalid != "key" else rows()
        flag = wrap(str(discovery))
        epochs = [top if changed and global_key and invalid != key else MAX_COUNT for key in ("global", "refs")]
        version = top if changed and parameter and invalid != "version" else MAX_COUNT
        clock = top if changed and invalid != "clock" else MAX_COUNT

        def fields(after):
            wrote = changed and after
            mark = wrote and not discovery
            cell = rows(0, frame, 0, int(parameter), negative if wrote else old, 4, *([0] * 8), int(mark))
            frames = rows(rows(*([0] * 37), version + int(wrote and parameter))) if changed else rows()
            counts = [n + int(wrote and global_key) for n in epochs]
            dirty = rows(rows(3), rows(0)) if mark else rows(rows(3))
            return (rows(cell), frames, keys, clock + int(wrote), *counts, flag, dirty, rows(rows(9)), 9,
                    wrap(str(wrote and discovery)))

        args = *fields(False), index, refs
        book.fuel, book.nodes = fuel, nodes
        entry = outcome(book, args, "Requires_3a_entry")
        allowed = invalid is None
        assert entry == book.quote(atom("Good", atom("Bit", wrap(str(allowed))))), invalid
        expected = atom("Fault")
        if allowed:
            data = atom("EmptyRecord")
            ordinals = (7, 9, 60, 72, 81, 120, 143, 248, 256, 257, 258)
            for key, value in reversed(list(zip(ordinals, fields(True), strict=True))):
                kind = "Bit" if key in (143, 258) else "Table" if key in (7, 9, 60, 248, 256) else "Word"
                data = atom("Field", key, atom(kind, value), data)
            expected = atom("Good", data)
        for guard in (False, True):
            book.fuel, book.nodes = fuel, nodes
            got = outcome(book, args, "Capture_3a_tree", guard=guard)
            assert got == book.quote(expected), (guard, invalid, got.pretty())

    trial()
    trial(discovery=True)
    trial(changed=False)
    trial(parameter=False, global_key=False)
    for invalid in ("cast", "cell", "key", "frame", "global", "refs", "version", "clock"):
        trial(invalid=invalid)


def bump_cells(book, fuel, nodes):
    """Check both fields of the update and the unsigned resize boundary."""
    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    def test(discovery, data, epoch, cell, allowed, final, clock):
        bit = wrap(str(discovery))
        table = rows(*(rows(x) for x in data))
        args = bit, table, epoch, cell
        book.fuel, book.nodes = fuel, nodes
        entry = outcome(book, args, "Requires_3a_entry")
        assert entry == book.quote(atom("Good", atom("Bit", wrap(str(allowed))))), args
        if final is None and allowed:
            # Checking this valid resize in the interpreter would allocate 2**32-1 rows.
            return
        book.fuel, book.nodes = fuel, nodes
        got = outcome(book, args, "Capture_3a_tree")
        if not allowed:
            assert got == book.quote(atom("Fault")), args
            return
        stamps = rows(*(rows(x) for x in final))
        old = atom("Field", 254, atom("Word", clock), atom("EmptyRecord"))
        updated = atom("Field", 253, atom("Table", stamps), old)
        want = atom("Field", 143, atom("Bit", bit), updated)
        assert got == book.quote(atom("Good", want)), args

    test(True, [2], MAX_COUNT, MAX_COUNT, True, [2], MAX_COUNT)
    test(False, [2], MAX_COUNT, MINUS_ONE, True, [2], MAX_COUNT)
    test(False, [2], MAX_COUNT, 0, False, None, None)
    test(False, [], 0, MAX_COUNT, False, None, None)
    test(False, [], 0, (1 << 32) - 1, False, None, None)
    test(False, [], 0, (1 << 32) - 2, True, None, None)
    test(False, [], 0, 0, True, [1], 1)
    test(False, [3, 5, 7], MAX_COUNT - 1, 1, True, [3, MAX_COUNT, 7], MAX_COUNT)
    test(False, [2], MINUS_ONE, 1, True, [2, 0], 0)
    test(False, [9], 7, 4, True, [9, 0, 0, 0, 8], 8)


def adaptation(book):
    # Columns 0, 9 and 11 hold the type kind, array kind and length storage.
    def array(kind, storage):
        return rows(5, *([0] * 8), kind, 0, storage)

    types = rows(*([rows()] * 13), array(1, 4), array(1, 8), array(3, 4))
    for table, natural, destination, elements, dynamic, answer in (
        (rows(), 13, 14, True, False, False),
        (types, MINUS_ONE, 14, True, False, False),
        (types, 13, 16, True, False, False),
        (types, 13, 13, False, False, False),
        (types, 13, 13, True, False, True),
        (types, 13, 14, False, False, True),
        (types, 13, 15, False, False, True),
        (types, 13, 15, True, True, False),
    ):
        args = table, destination, wrap(str(elements)), natural, wrap(str(dynamic))
        value = outcome(book, args, "Capture_3a_tree")
        assert value.pretty() == f"S.Good{{S.Bit{{{answer}{{}}}}}}", (natural, destination, value)


def check(name, folder):
    if name == "cg_sp_slot_addr":
        from emission_calls import long_sequence
        long_sequence(folder)
    if name == "cg_resolve_pointer":
        from changes import reject_wasm
        reject_wasm(folder, json.loads((folder / "receipt.json").read_text()), [
            ("skip resolver zero", "420053", "420153"),
            ("extend one-byte range", "4280015a", "4281015a"),
            ("extend two-byte range", "428080015a", "428180015a"),
            ("change continuation bit", "42800184", "42810184"),
            ("change second digit", "420787", "420687"),
        ], goal="BACKEND.ran")
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    if name == "cg_value_array_adaptation":
        return adaptation(book)
    # Nested encoders need a deeper Python stack. Each independent input
    # still has the usual reduction and term limits for a closed example.
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    try:
        width = name in ("cc_transfer_width", "cc_map_value")
        sys.setrecursionlimit(max(limit, 40_000 if width or name in ("cc_indirect", "cc_helper_indirect") else 20_000))
        if name == "cg_resolve_pointer":
            return pointer(book)
        if name == "cc_indirect":
            return frame_cases(book, folder)
        if name == "cc_helper_indirect":
            return helper_cases(book, folder)
        if name == "opt_kill_mutable_arrays":
            return mutable_arrays(book, folder, fuel, nodes)
        if name == "cg_vector_memory":
            return vector_memory(book, folder, fuel, nodes)
        if name == "life_bump_gval_cell":
            return bump_cells(book, fuel, nodes)
        if name == "life_set_refs":
            return set_refs(book, fuel, nodes)
        if name == "cg_ws_push_ext_line":
            return extension_lines(book, fuel, nodes)
        trials = width_cases(name, folder) if width else cases(name)
        for args, allowed, answers in trials:
            book.fuel, book.nodes = fuel, nodes
            condition = outcome(book, args, "Requires_3a_entry")
            expected = "S.Fault{}" if allowed is None else f"S.Good{{S.Bit{{{allowed}{{}}}}}}"
            assert condition.pretty() == expected, (name, args, condition)
            value = outcome(book, args, "Capture_3a_tree")
            assert value.name == (".Semantics_3a_Good" if answers else ".Semantics_3a_Fault"), (name, args, value)
            if name == "warn":
                # The inlined warn_at must check the selected location on
                # both paths, even when a match would end the scan early.
                book.fuel, book.nodes = fuel, nodes
                actual = outcome(book, args, "Capture_3a_tree", guard=True)
                assert actual == (value if allowed else book.quote(wrap("Semantics_3a_Fault"))), (name, args, actual)
    finally:
        sys.setrecursionlimit(limit)
