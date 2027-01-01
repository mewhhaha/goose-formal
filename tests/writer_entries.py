"""Check exact call arguments, byte prefixes and record changes for code writers."""
import json
import sys
from pathlib import Path

from changes import reject_body_uses, reject_wasm
from channel_entries import EMPTY, buffer, word
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MAX_COUNT, MINUS_ONE, outcome, rows


def fields(items):
    result = EMPTY
    for key, value in reversed(items):
        result = atom("Field", key, value, result)
    return result


def flag(value):
    return wrap(str(value))


def fits(value):
    return -(1 << 31) <= value < 1 << 31


class Body:
    """Give each call a unique answer, keyed by its actual input fields."""

    def __init__(self, *, params=2, locals_=False, frame=None, used=3):
        self.event_rows = [(11, 12, 13)]
        self.data = b"\0\xff"
        self.locals = table((13,)) if locals_ else None
        self.params = params
        self.frame = frame
        self.used = used
        self.active = False
        self.serial = 0
        self.replies = {}
        self.allowed = True
        self.initial = self.inputs()

    @property
    def events(self):
        return table(*self.event_rows)

    def inputs(self):
        parts = [self.events, flag(True), rows(*self.data)]
        if self.locals is not None:
            parts.append(self.locals)
        parts.append(self.params & MINUS_ONE)
        if self.frame is not None:
            parts.extend([self.frame & MINUS_ONE, self.used & MINUS_ONE, flag(self.active)])
        return parts

    def record(self, *columns, borrowed=False):
        data = {0: atom("Table", self.events), 1: bit(True), 2: buffer(self.data), 25: word(self.params)}
        if borrowed:
            # A borrowed record names the view, a byte writer the buffer.
            data[2] = atom("View", 0, len(self.data), rows(*self.data))
        if self.locals is not None:
            data[3] = atom("Table", self.locals)
        if self.frame is not None:
            data.update({33: word(self.frame), 34: word(self.used), 35: bit(self.active)})
        return fields([(k, data[k]) for k in columns or sorted(data)])

    def add(self, name, args, result):
        key = EMPTY
        for arg in reversed(args):
            key = pair(arg, key)
        self.replies[name] = pair(pair(key, result), self.replies.get(name, EMPTY))

    def write(self, name, args, columns=(0, 2), result=None):
        self.serial += 1
        self.data = bytes((0x80 + self.serial, 0, self.serial))
        if 0 in columns:
            self.event_rows = [(self.serial, 9, 8), (12, 13, 14)]
        if 3 in columns:
            self.locals = table((72,), (74,))
        if 35 in columns:
            self.active = False
        reply = self.record(*columns) if columns else buffer(self.data)
        self.add(name, args, reply if result is None else pair(word(result), reply))

    def access(self, slot, name="get"):
        self.allowed &= fits(slot)
        self.write(name, (self.record(0, 1, 2, 25, borrowed=True), word(slot)))

    def resolve(self, helper):
        self.write("resolve", (fields([(54, word(helper))]), self.record(2, borrowed=True)), (2,))

    def save(self, wide):
        self.allowed &= fits(self.params + 1)
        self.write("save", (self.record(0, 1, 2, 3, 25, borrowed=True), word(126 if wide else 127)), (0, 2, 3), result=37)

    def signed(self, value):
        if -64 <= value < 64:
            self.data += bytes((66, value & 127))
        else:
            self.write("signed", (buffer(self.data), word(66), word(value)), ())

    def call(self, index):
        self.data += b"\x10"
        if index < 128:
            self.data += bytes((index,))
        elif index < 16384:
            self.data += bytes((128 | (index & 127), index >> 7))
        else:
            self.write("unsigned", (buffer(self.data), word(index)), ())

    def case(self, values, names, *, prefix=(), wide=None, returned=None):
        args = [*prefix, *self.initial, *values, *(self.replies.get(n, EMPTY) for n in names)]
        if wide is not None:
            args.append(flag(wide))
        result = self.record()
        if returned is not None:
            result = pair(word(returned), result)
        return tuple(args), result if self.allowed else None


SLOTS = (0, -1, (1 << 31) - 1, -(1 << 31), 1 << 31, -(1 << 31) - 1)


def scaled():
    for index in SLOTS:
        for wide in (False, True):
            b = Body()
            b.access(index)
            if not wide:
                b.data += b"\xa7"
            b.write("scale", (b.record(2, borrowed=True), word(8), bit(wide)), (2,))
            b.write("op", (buffer(b.data), word(106), bit(wide)), ())
            yield b.case([index & MINUS_ONE, 8], ["get", "op", "scale"], wide=wide)


def headers():
    for helper, omit in ((-1, False), (0, True), (7, False), (128, False), (17000, False)):
        for header in (5, 1 << 31):
            for wide in (True, False):
                b = Body()
                if not omit and helper >= 0:
                    b.access(header)
                    b.write("const", (buffer(b.data), word(8 if wide else 4), bit(wide)), ())
                    b.call(helper)
                yield b.case([header, 4], ["get", "const", "unsigned"],
                             prefix=(flag(omit), helper & MINUS_ONE), wide=wide)


def parameters():
    for helper in (-1, 0, 127, 128, 20000):
        for checked in (False, True):
            b = Body()
            if helper >= 0 and checked:
                for slot in (0, 1):
                    b.access(slot)
                    b.resolve(helper)
                    b.access(slot, "set")
            yield b.case([flag(checked)], ["get", "set", "resolve"], prefix=(helper & MINUS_ONE,))


def locations():
    for helper in (-1, 0, 17000):
        for slot, params in ((-1, 0), (0, -1), (1 << 31, 0), (3, (1 << 31) - 1), (4, MAX_COUNT)):
            for wide in (True, False):
                b = Body(params=params, locals_=True)
                if helper >= 0:
                    b.access(slot)
                    b.resolve(helper)
                    b.save(wide)
                yield b.case([slot & MINUS_ONE], ["save", "get", "resolve"], prefix=(helper & MINUS_ONE,),
                             wide=wide, returned=slot if helper < 0 else 37)


def temporaries():
    def case(*, align=8, size=6, frame=3, used=11, params=2, relative=False, storage=0, index=0, wide=False):
        b = Body(locals_=True, params=params, frame=frame, used=used)
        types = table((0, 0, 0, 0, 0, 0, 0, 0, align, 0, 0, storage))
        program = fields([(5, atom("Table", types))])
        if index != 0:
            b.allowed = False
        else:
            b.add("relative", (program, word(index)), bit(relative))
            b.add("size", (program, word(index), bit(wide)), word(size))
            space = 10 if relative and storage == 0 else max(size, 1)
            offset = used
            if align > 1:
                b.allowed &= used + align <= MAX_COUNT
                offset = (used + align - 1) & -align
            b.allowed &= fits(frame) and offset + space <= MAX_COUNT
            prior = b.record(34, 35, borrowed=True)
            b.used, b.active = 77, True
            b.add("frame", (prior, word(space), word(align)), pair(word(29), b.record(34, 35)))
            b.write("address", (b.record(0, 1, 2, 25, 33, 35, borrowed=True), word(29), bit(wide)), (0, 2, 35))
            b.save(wide)
        return b.case([index & MINUS_ONE], ["size", "save", "frame", "address", "relative"],
                      prefix=(types,), wide=wide, returned=37)

    for wide in (False, True):
        for size in (-1, 0, 1, 31, MAX_COUNT):
            yield case(size=size, wide=wide)
        for storage in (0, 1):
            yield case(size=15, relative=True, storage=storage, wide=wide)
    for position in (-1, 1):
        yield case(index=position)
    for count in (MAX_COUNT, 1 << 31, (1 << 31) - 2):
        yield case(params=count)
    for index in SLOTS:
        yield case(frame=index)
    for align in (-1, 0, 1, 2, 8):
        yield case(align=align, used=MAX_COUNT - 6)


def wire():
    for value in (-1000, -65, -64, -1, 0, 63, 64, MAX_COUNT):
        for slot in (7, 1 << 31):
            b = Body()
            b.access(slot)
            b.signed(value)
            b.data += b"\x7c"
            b.access(slot, "set")
            yield b.case([slot, value & MINUS_ONE], ["get", "set", "signed"])


def repoint():
    for slot in SLOTS:
        for wide in (False, True):
            b = Body()
            if wide:
                b.access(slot)
                b.data += b"\xfd"
                b.write("unsigned", (buffer(b.data), word(30)), ())
                b.data += b"\0"
            else:
                b.write("signed", (buffer(b.data), word(66), atom("Limit", flag(True), 32)), ())
                b.data += b"\x83"
                b.access(slot)
                b.data += b"\xad\x84"
            yield b.case([slot & MINUS_ONE], ["get", "unsigned", "signed"], wide=wide)


def fixes():
    def case(old, new, checked, pos=3, leading=(4, 5, 6), helper=131):
        b = Body()
        for slot in (0, *leading):
            b.access(slot)
        if old >= 0:
            b.access(old)
        elif old == -1:
            b.signed(0)
        else:
            b.write("signed", (buffer(b.data), word(66), atom("Limit", flag(False), 63)), ())
        if new >= 0:
            b.access(new)
        else:
            b.signed(0)
        if checked:
            b.access(pos)
        b.call(helper if checked else 3)
        return b.case([*leading, old & MINUS_ONE, new & MINUS_ONE, flag(checked), pos & MINUS_ONE],
                      ["get", "unsigned", "signed"], prefix=(3, helper))

    for old in (-2, -1, 0, 1 << 31):
        for new in (-1, 7, 1 << 31):
            for checked in (False, True):
                yield case(old, new, checked)
    for checked in (False, True):
        yield case(-1, -1, checked, 1 << 31)
    for index in range(3):
        slots = [4, 5, 6]
        slots[index] = 1 << 31
        yield case(7, 8, True, leading=slots)
    yield case(1, 1, True, helper=20000)


def messages():
    for position in range(3):
        for slot in SLOTS:
            for wide in (False, True):
                values = [5, 6, 7]
                values[position] = slot
                data, length, cursor = values
                b = Body()
                for index in (cursor, data, length):
                    b.access(index)
                b.data += b"\xfc\x0a\0\0"
                b.access(cursor)
                b.access(length)
                b.write("op", (buffer(b.data), word(106), bit(wide)), ())
                b.access(cursor, "set")
                yield b.case([n & MINUS_ONE for n in values], ["get", "set", "op"], wide=wide)


def tail_destinations():
    """Only the chosen node and parent should supply the new destination."""
    def case(wide, *, destination=1, field=1, header=-1, state=0, params=2, type_id=-3):
        body = Body(locals_=True, params=params)
        integer, lifetime, entry = (1 << 33) + 1, 23, 24
        nodes = table((99,) + (0,) * 10, (integer,) + (0,) * 9 + (type_id & 0xFFFFFFFF,))
        states = table((91,))
        parents = table((0,) * 11, (11, header, lifetime, 0, 0, 0, state, 87, -1, entry, -1))
        before = fields([(13, atom("Table", states)), (14, atom("Table", parents))])
        after_states, after_parents = table((93,), (94,)), table((56,) * 11)
        after = fields([(13, atom("Table", after_states)), (14, atom("Table", after_parents))])

        body.allowed &= destination == 1 and field == 1 and state < 1
        body.access(header)
        body.write("const", (buffer(body.data), word(integer), bit(wide)), ())
        body.write("op", (buffer(body.data), word(106), bit(wide)), ())
        body.save(wide)
        body.add("destination", (before, word(type_id), word(37), word(lifetime), bit(False),
                                 bit(False), bit(False), word(entry), word(state)), pair(word(17), after))

        args = (nodes, *body.initial[:4], states, parents, body.initial[4],
                destination & MINUS_ONE, field & MINUS_ONE,
                *(body.replies[n] for n in ("save", "get", "const", "op", "destination")), flag(wide))
        result = fields([(0, atom("Table", body.events)), (1, bit(True)), (2, buffer(body.data)),
                         (3, atom("Table", body.locals)), (13, atom("Table", after_states)),
                         (14, atom("Table", after_parents)), (25, word(params))])
        return args, pair(word(17), result) if body.allowed else None

    for wide in (False, True):
        for state in (-1, 0, 1):
            yield case(wide, state=state)
        for index in (-1, 2):
            yield case(wide, destination=index)
            yield case(wide, field=index)
        for header in SLOTS:
            yield case(wide, header=header, type_id=15)
        for params in (-(1 << 31) - 2, (1 << 31) - 2, (1 << 31) - 1, MAX_COUNT):
            yield case(wide, params=params)


def cursor_slots():
    for wide in (False, True):
        for dynamic in (False, True):
            for header, params, middle in [
                *((h, 2, 37) for h in SLOTS),
                (5, (1 << 31) - 2, 123),  # Only the second save would overflow.
                (5, (1 << 31) - 1, 123),
                (5, 2, 1 << 31),  # Only the dynamic path reads the first result.
                (5, 2, -(1 << 31)),
            ]:
                b = Body(locals_=True, params=params)
                def save(slot, length):
                    b.allowed &= fits(params + length)
                    args = b.record(0, 1, 2, 3, 25, borrowed=True), word(126 if wide else 127)
                    b.write("save", args, (0, 2, 3), result=slot)

                def emit(name, value):
                    b.write(name, (buffer(b.data), word(value), bit(wide)), ())

                b.access(header)
                emit("load", 2)
                save(middle, 1)
                if dynamic:
                    b.access(header)
                    emit("const", 24 if wide else 12)
                    emit("op", 106)
                    b.access(middle)
                    b.access(middle)
                    emit("const", 1)
                    emit("op", 113)
                    b.data += b"\x50\x45\x1b" if wide else b"\x1b"
                    save(53, 2)
                args, result = b.case([header & MINUS_ONE], ["save", "get", "const", "op", "load"],
                                      wide=wide, returned=53 if dynamic else middle)
                yield (*args, flag(dynamic)), result


class Publishing(Body):
    def __init__(self, serial, *, wide, missing, recording=True):
        self.recording = recording
        self.counter = serial
        self.labels = [3]
        self.wide = wide
        self.missing = missing
        super().__init__()

    def inputs(self):
        return [self.events, flag(self.recording), rows(*self.data), table(*[(label,) for label in self.labels]),
                self.params, self.counter & MINUS_ONE]

    def record(self, *columns, borrowed=False):
        data = {0: atom("Table", self.events), 1: bit(self.recording), 2: buffer(self.data), 25: word(self.params),
                6: atom("Table", table(*[(label,) for label in self.labels])), 26: word(self.counter)}
        if borrowed:
            data[2] = atom("View", 0, len(self.data), rows(*self.data))
        return fields([(k, data[k]) for k in columns or sorted(data)])

    def emit(self, name, value):
        self.write(name, (buffer(self.data), word(value), bit(self.wide)), ())

    def begin(self, result_type=64):
        self.allowed &= self.counter < (1 << 63) - 1
        args = self.record(0, 1, 2, 6, 26, borrowed=True), word(4), word(result_type)
        self.counter += 1
        self.labels.append(self.counter)
        if self.missing == "begin":
            self.labels.clear()
        self.write("begin", args, (0, 2, 6, 26), result=99)

    def end(self):
        self.allowed &= bool(self.labels)
        args = self.record(0, 1, 2, 6, borrowed=True),
        if self.labels:
            self.labels.pop()
        if self.missing == "end":
            self.labels.clear()
        self.write("end", args, (0, 2, 6))


def publish_at():
    for stats in (False, True):
        for dynamic in (False, True):
            for wide in (False, True):
                for slot, top, serial, missing in [
                    (5, 6, 17, None), (-1, 8, 3, None), (1 << 31, 8, 3, None), (5, -(1 << 31) - 1, 3, None),
                    (7, 9, (1 << 63) - 1, None), (7, 9, (1 << 63) - 2, None),
                    (7, 9, 2, "begin"), (7, 9, 2, "end"),
                ]:
                    b = Publishing(serial, wide=wide, missing=missing)
                    b.access(slot)
                    b.access(top)
                    b.emit("store", 0)
                    if stats:
                        if dynamic:
                            b.access(slot)
                            b.data += b"\x23\x0a"
                            b.emit("op", 79)
                            b.begin()
                        b.access(top)
                        b.access(slot)
                        b.emit("load", 24 if wide else 12)
                        b.emit("op", 75)
                        b.begin()
                        b.access(slot)
                        b.access(top)
                        b.emit("store", 24 if wide else 12)
                        b.end()
                        if dynamic:
                            b.end()
                    args, result = b.case([slot & MINUS_ONE, top & MINUS_ONE],
                                          ["get", "op", "load", "store", "begin", "end"], wide=wide)
                    yield (*args, flag(stats), flag(dynamic)), result


def capacities():
    for ordinary in (False, True):
        for wide in (False, True):
            for recording in (False, True):
                for header, serial, missing in [
                    (2, 5, None), (1 << 31, 5, None), (-(1 << 31), (1 << 63) - 2, None),
                    (7, (1 << 63) - 1, None), (7, 5, "begin"),
                ]:
                    b = Publishing(serial, wide=wide, missing=missing, recording=recording)
                    if not ordinary:
                        b.access(header)
                        b.emit("load", 5)
                        b.emit("const", 5)
                        b.emit("op", 70)
                        b.begin(126 if wide else 127)
                        b.access(header)
                        b.emit("load", 4)
                        b.data += bytes((41 if wide else 40, 0, 0))
                        # The next get must see both the row recorded before
                        # the else byte and the buffer including that byte.
                        if recording:
                            b.event_rows.append((len(b.data), 0, 5))
                        b.data += b"\x05"
                    b.access(header)
                    b.emit("load", 3)
                    if not ordinary:
                        b.end()
                    yield b.case([header & MINUS_ONE], ["get", "const", "op", "load", "begin", "end"],
                                 prefix=(flag(ordinary),), wide=wide)


def array_anchors():
    # Keep the second row distinct so indexing the first one cannot pass.
    def row(kind, width):
        return rows(*([0] * 9 + [kind, 0, width & MINUS_ONE] + [0] * 12))

    for wide in (False, True):
        for kind, width, header, anchor, index in [
            *((kind, width, 3, 5, 1) for kind, width in (
                (1, 0), (2, 1), (2, 0), (0, 1), (1, 2), (0, 4), (0, 0), (1, -1), (0, 1 << 32))),
            *((1, 0, slot, 5, 1) for slot in SLOTS),
            *((2, 4, 3, slot, 1) for slot in SLOTS),
            (0, 2, 3, 5, 0), (0, 2, 3, 5, 2), (1, 0, 3, 5, -1),
        ]:
            b = Body()
            types = rows(row(0, 8), row(kind, width))
            b.allowed = 0 <= index < 2
            if index == 0:
                kind, width = 0, 8
            if kind == 1 and width == 0:
                mode, width = 6, 1
            elif kind == 2:
                mode, width = 5, 16 if wide else 8
            else:
                mode = {1: 1, 2: 2, 4: 3}.get(width, 4)

            def emit(name, value):
                b.write(name, (buffer(b.data), word(value), bit(wide)), ())

            for offset, value in [(4, None), (5, mode), (0, width), (1, 0), (3, int(mode == 6))]:
                b.access(header)
                if offset in (4, 0):
                    b.access(anchor)
                if value is not None:
                    emit("const", value)
                if offset == 0:
                    emit("op", 106)
                emit("store", offset)
            yield b.case([header & MINUS_ONE, anchor & MINUS_ONE, index & MINUS_ONE],
                         ("get", "const", "op", "store"), prefix=(types,), wide=wide)


def copies():
    """The prefix walk runs even when its answer skips every writer."""
    def case(size, destination, source, wide, *, tail=1, last=2, first=3, amount=5):
        body = Body()
        nodes = table((first, *([0] * 9), 1), (amount, *([0] * 9), last))
        types = table((8, *([0] * 15), 0), (8, *([0] * 15), tail), (4,))
        program = fields([(4, atom("Table", nodes)), (5, atom("Table", types))])
        module = fields([(47, bit(False)), (61, word(9))])
        body.add("prefix", (program, word(0)), word(size))
        body.allowed &= tail == 1 and last == 2 and -(1 << 63) <= first + amount < 1 << 63
        if size:
            for slot in (destination, source):
                body.access(slot)
                body.write("canonical", (module, body.record(2, borrowed=True), word(size), bit(wide)), (2,))
            body.write("const", (buffer(body.data), word(size), bit(wide)), ())
            body.data += bytes((252, 10, 0, 0))
        return body.case([0, destination & MINUS_ONE, source & MINUS_ONE], ["prefix", "get", "const", "canonical"],
                         prefix=(nodes, types, flag(False), 9), wide=wide)

    for wide in (False, True):
        for slot in SLOTS:
            yield case(8, slot, 7, wide)
            yield case(-1, 7, slot, wide)
            yield case(0, slot, slot, wide)
        yield case(0, 1, 2, wide, tail=2)
        yield case(0, 1, 2, wide, last=1)
        yield case(0, 1, 2, wide, first=(1 << 63) - 1)


def examples(book, name, evidence=None):
    cases = {
        "cg_index_add_scaled": scaled,
        "cg_publish_header": headers,
        "cg_sp_resolve_params": parameters,
        "cg_resolve_location": locations,
        "cg_temporary": temporaries,
        "cg_wire_add_i64": wire,
        "wB_slice_repoint": repoint,
        "cg_sp_call_fix": fixes,
        "cg_message_bytes": messages,
        "cg_frame_tail_destination": tail_destinations,
        "cg_region_cursor_slot": cursor_slots,
        "cg_region_publish_at": publish_at,
        "cg_owner_read_capacity": capacities,
        "cg_set_array_anchor": array_anchors,
        "cg_copy_frame_prefix": copies,
    }[name]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 50000))
        if name == "cg_owner_read_capacity":
            row_conditions(book, evidence)
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == (expected is not None), (count, good.pretty())
            if expected is not None:
                for checked in (False, True):
                    if name == "cg_set_array_anchor":
                        # Each complete computation checks five writes and their guards.
                        book.fuel, book.nodes = fuel, size
                    got = outcome(book, args, "Capture_3a_tree", guard=checked)
                    want = book.quote(atom("Good", expected))
                    assert got == want, (count, checked, got.pretty(), want.pretty())
        print("Checked", count, "entries, exact records and guarded calls for", name, flush=True)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def buffer_conditions(evidence):
    """Only a writable byte field can receive a new prefix."""
    from trusted import contracts

    code = ["field", "f", "code"]
    events = ["field", "f", "events"]
    writer = ["wb_signed_op", code, 66, "amount"]

    def parse(condition):
        return contracts.parse_contracts(json.dumps([{"function": "cg_wire_add_i64", "requires": condition}]).encode(),
                                         evidence)

    for condition in (
        ["after-push", code, True],
        ["after-push", events, 0, True],
        ["after-push", code, True, True],
        ["after-push", code, -1, True],
        ["after-push", code, 256, True],
        ["after-push", code, 66, 0],
        ["after", writer, "answer", True],
        ["after", writer, 0],
        ["after", ["wb_signed_op", events, 66, "amount"], True],
        ["after", ["wb_signed_op", code, 256, "amount"], True],
        ["after", ["wb_signed_op", code, True, "amount"], True],
        ["after", ["wb_signed_op", code, 66], True],
    ):
        try:
            parse(condition)
        except ValueError as exc:
            assert str(exc).startswith("contract:"), exc
        else:
            raise AssertionError(f"accepted malformed byte update {condition!r}")
    # A computed byte requires a checked conversion, including a byte
    # passed as the opcode in the key of a known writer.
    expr = ["unsigned", "amount"]
    for valid in (["after-push", code, expr, True], ["after", ["wb_signed_op", code, expr, "amount"], True]):
        assert "G.CheckedNarrow{8n" in parse(valid).program()
    step = ["after-push", code, 66, 0, ["==", ["len", code], 2]]
    assert "f.code.push(66, 0)" in contracts.describe(step)
    assert "G.Settle{" in parse(step).program()


def row_conditions(book, evidence):
    """Only a complete, in-order, typed row can extend an appendable table."""
    import copy
    from trusted import capture, contracts

    name = "cg_owner_read_capacity"
    code, events = ["field", "f", "code"], ["field", "f", "events"]
    cells = [["start", ["len", code]], ["operand", 0], ["opcode", 5]]

    def parse(expr, source=evidence):
        return contracts.parse_contracts(json.dumps([{"function": name, "requires": expr}]).encode(), source)

    def push(row=cells, test=True, field=events):
        return ["after-row-push", field, row, test]

    for invalid in (
        ["after-row-push", events, cells],
        push([]),
        push(cells[:-1]),
        push(cells + [cells[0]]),
        push([cells[0], cells[0], cells[2]]),
        push(cells[::-1]),
        push([["missing", 0], *cells[1:]]),
        push([["start", True], *cells[1:]]),
        push([["start", ["unsigned", "header"]], *cells[1:]]),
        push([*cells[:2], ["opcode", "header"]]),
        push([*cells[:2], ["opcode", 256]]),
        push([*cells[:2], ["opcode"]]),
        push(field=["field", "f", "labels"]),
        push(field=["field", "m", "events"]),
        push(field=code),
        push(test=0),
    ):
        try:
            parse(invalid)
        except ValueError as exc:
            assert str(exc).startswith("contract:"), exc
        else:
            raise AssertionError(f"accepted malformed row update {invalid!r}")
    for edit in ("hidden", "reordered", "read only", "other record", "unwritten", "fixed", "wider"):
        source = copy.deepcopy(evidence)
        body, = (r for r in capture.projected_records(source["functions"][0]) if r["name"] == "CgBody&")
        table, = (f["table"] for f in body["observed"] if f["name"] == "events")
        if edit == "hidden":
            table["columns"].pop()
        elif edit == "reordered":
            table["columns"].reverse()
        elif edit == "read only":
            del table["append"]
        elif edit == "other record":
            source["functions"][0]["emission"]["written"] = 1
        elif edit == "unwritten":
            source["functions"][0]["emission"]["pushes"].remove(0)
        elif edit == "fixed":
            table["mode"] = "slice"
        else:
            table["columns"][0]["type"] = 5
        try:
            parse(push(), source)
        except ValueError as exc:
            assert str(exc).startswith("contract:"), exc
        else:
            raise AssertionError(f"accepted a row against a {edit} projection")
    assert "f.events.push(" in contracts.describe(push())

    def evaluate(expr, args):
        value = contracts.render(parse(expr).entry, (lambda n: n, wrap))
        env = book.invoke("Capture_3a_inputs", args)
        return book.quote(book.invoke("Goose_3a_eval", (value, env, wrap("Semantics_3a_Exact"))))

    # Substitute the new cells into the postcondition. Reading the
    # appended row should agree with that expression without a row update, and
    # leave both the old rows and neighboring fields intact.
    args, _ = next(capacities())
    for opcode in (5, 6):
        def check(size, start, operand, actual):
            return ["&&", ["==", ["len", events], size],
                    ["&&", ["==", ["cell", events, 0, "start"], 11],
                     ["&&", ["==", start, ["len", code]],
                      ["&&", ["==", operand, 0], ["==", actual, opcode]]]]]

        post = check(2, *[["cell", events, 1, col] for col, _ in cells])
        equivalent = check(1, *[v for _, v in cells])
        want = book.quote(atom("Good", bit(opcode == 5)))
        assert evaluate(push(test=post), args) == evaluate(equivalent, args) == want

    # Computed cells are narrowed with checks, including when a later
    # condition might not need their value.
    for index, value, lo, hi in [(0, "header", -(1 << 31), 1 << 31), (2, ["unsigned", "header"], 0, 256)]:
        row = cells.copy()
        row[index] = [cells[index][0], value]
        update = push(row, ["==", ["len", events], 2])
        for number in (lo - 1, lo, hi - 1, hi):
            changed = (*args[:7], number & MINUS_ONE, *args[8:])
            want = atom("Good", bit(True)) if lo <= number < hi else atom("Fault")
            assert evaluate(update, changed) == book.quote(want)


def changed_rows(folder):
    """The replay audit must bind every cell to the checked entry definition."""
    from trusted import contracts, kernel

    evidence = json.loads((folder / "capture.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    raw = (folder / "contracts.json").read_bytes()

    def audit(data):
        contracts.parse_contracts(data, evidence).audit(proof, kernel.contract_nat, kernel.constructor)

    def rows_in(expr):
        if type(expr) is list:
            if expr[0] == "after-row-push":
                yield expr[2]
            for part in expr[1:]:
                yield from rows_in(part)

    audit(raw)
    rules = json.loads(raw)
    entry, = (r["requires"] for r in rules if r["function"] == "cg_owner_read_capacity")
    found = list(rows_in(entry))
    assert len(found) == 2  # both widths
    for cells in found:
        for cell, wrong in zip(cells, (0, 1, 6), strict=True):
            original = cell[1]
            assert original != wrong
            cell[1] = wrong
            try:
                audit(json.dumps(rules).encode())
            except ValueError as exc:
                assert "unexpected entry definition" in str(exc), exc
            else:
                raise AssertionError(f"accepted changed event cell {cell[0]}")
            cell[1] = original


def frame_copies():
    """Only a buffer copy takes the preceding draft from the next row append."""
    from trusted import procedure as p

    for instruction in ("Copy", "Fill"):
        plan = p.Planner({0: "rows", 5: "code"}, {}, 0, rows=True)
        frame = ("frame",)
        # Stack operands in reverse instruction order. The three-byte
        # literal and the nine-byte event use the same scratch frame.
        plan.trace.stack = [
            ("at", 0, False, "cursor"), frame, ("number", 9),
            frame, None,
            ("at", 5, False, "cursor"), None, None,
            frame, frame, ("number", 3),
        ]
        items = plan.items([["Step", [op]] for op in ("Copy", instruction, "StoreByte", "Copy")])
        growth = ("Growing", 0)
        assert [x["parts"] for x in items] == [[p.FRAME], [p.BYTES], [p.FRAME], [growth]]
        plan.place_frame(items, None)
        first = p.BYTES if instruction == "Copy" else growth
        assert [x["parts"] for x in items] == [[first], [p.BYTES], [growth], [growth]]


def shared_prefixes():
    """A later key uses both the earlier result and its buffer."""
    import proof_paths as paths
    import proof_stages
    from proof_terms import Term

    literal = paths.constant_bits(255, 64)
    prefix = Term("Bits_3a_truncate", (Term("#", (64,)), literal))
    short = Term("$short")
    original = prefix
    for _ in range(12):
        prefix = Term(".Semantics_3a_Pair", (prefix, prefix))
    normal = paths.full_width(prefix)
    named = proof_stages.replaced(prefix, {original: short, literal: Term("$unused")})
    for term, leaf in [(normal, literal), (named, short)]:
        for _ in range(12):
            left, right = term.args
            assert left is right
            term = left
        assert term == leaf

    # Each new question includes the previous buffer twice. The
    # assumption for this path should use the same name as its test.
    search = paths.Search(paths.Book(""), {"answers": "S.Atom", "xs": "List<&2,Nat>"},
                          "calls", remember=True, share_updates=True)
    data = Term("$xs")
    for _ in range(10):
        arg = Term(".Semantics_3a_Buffer", (data,))
        tail = Term(".Semantics_3a_Pair", (arg, Term(".Semantics_3a_EmptyRecord")))
        key = Term(".Semantics_3a_Pair", (arg, tail))
        response = Term("Semantics_3a_recall", (Term("$answers"), key))
        data = Term("Semantics_3a_answer__bytes", (response,))
    test = Term("Nat.cmp", (Term("Semantics_3a_count", (data,)), Term("#", (0,))))
    search.facts[test] = ("fact", "EQ", "Cmp")
    search.facts.open(everything=True)
    try:
        given, = search.known()
        assert "callsExpr" in given
        assert given == f"+fact: {{EQ{{}} == {search.spell(test)} : Cmp}}"
    finally:
        search.facts.close()

    # The body emits two literal groups. Only realign a length test
    # when the same bytes occur in one group elsewhere in the goal.
    def append(xs, *values):
        part = paths.proof_callees.listed([Term("#", (n,)) for n in values])
        return Term("Semantics_3a_concat", (xs, part))

    xs = Term("$xs")
    split = append(append(xs, 80, 69), 27)
    merged = append(xs, 80, 69, 27)
    wrong = append(xs, 80, 69, 26)
    assert search.joined_bytes((split,), other=(wrong,)) is None
    assert "bytes" not in search.used_guards
    length = Term("Semantics_3a_count", (merged,))
    before, after, lemma = search.joined_bytes((split,), other=(length,))
    assert before == split and after == merged and "Parts.assoc(" in lemma
    assert "bytes" in search.used_guards


def literal_image(folder, receipt):
    """The quoted frame bytes must still agree with the module's active segments."""
    from trusted.layout import audit_layout
    functions = json.loads((folder / "capture.json").read_bytes())["functions"]
    module = (folder / "Module.wasm").read_bytes()
    target = receipt["wasm"]
    view, = target["static_views"]
    assert view["bytes"] == [252, 10, 0, 0]
    audit_layout(module, target, functions)
    for wrong in (dict(view, bytes=[252, 11, 0, 0]), dict(view, address=view["address"] + 1)):
        try:
            audit_layout(module, dict(target, static_views=[wrong]), functions)
        except ValueError as error:
            assert "saved byte view" in str(error) or "absent from active segments" in str(error)
        else:
            raise AssertionError("accepted changed memory.copy bytes")


def private_copy(book):
    """The image must cover this exact copy and the destination must fit in the frame."""
    def wasm(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    def state(memory):
        area = wasm("Area", 5, memory, wasm("Unknown"))
        return wasm("Writing", wasm("Saved"), rows(3), rows(4), 2, 1, 7, area)

    initial = wasm("SetAt", 0, wasm("Small", 36), wasm("BaseLocals"))
    stack = wasm("Push", wasm("Long", 123), wasm("EmptyStack"))
    payload = (252, 10, 0, 0)
    old = wasm("BaseLocals")
    view = wasm("ImageAt", 4, 7, 5, 63, rows(*payload), old)
    local = wasm("SetAt", 1, wasm("Long", 5), view)
    trap = wasm("Trap")

    def copy(dst, *, source=(4, 7, 5), length=4, saved=local):
        args = (wasm("Static", *source), state(initial), length, dst, saved, stack)
        return book.quote(book.invoke("Wasm_3a_transfer", args))

    def expected(at, fits):
        memory = initial
        for offset, byte in enumerate(payload, at):
            memory = wasm("SetAt", offset, wasm("Small", byte), memory)
        after = wasm("Run", local, stack, state(memory))
        return book.quote(wasm("Fork", flag(fits), after, trap))

    target = wasm("Frame", 1)
    assert copy(target) == expected(1, True)
    assert copy(wasm("Frame", 2)) == expected(2, False)
    assert copy(wasm("Small", 1)) == book.quote(trap)
    assert copy(target, saved=old) == book.quote(trap)
    for address in ((3, 7, 5), (4, 6, 5), (4, 7, 4)):
        assert copy(target, source=address) == book.quote(trap)
    for size in (0, 3, 5):
        assert copy(target, length=size) == book.quote(trap)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    count, known = {
        "cg_index_add_scaled": (16, {"cg_get", "cg_scale_index", "wa_op"}),
        "cg_publish_header": (21, {"cg_get", "wa_const", "wb_u"}),
        "cg_sp_resolve_params": (23, {"cg_get", "cg_resolve_pointer", "cg_set"}),
        "cg_resolve_location": (16, {"cg_get", "cg_resolve_pointer", "cg_save"}),
        "cg_frame_tail_destination": (38, {"cg_get", "wa_const", "wa_op", "cg_save", "cg_destination"}),
        "cg_temporary": (23, {"cg_frame", "cg_frame_address", "cg_relative_type", "cg_save", "cg_size"}),
        "cg_wire_add_i64": (17, {"cg_get", "cg_set", "wb_signed_op"}),
        "wB_slice_repoint": (37, {"cg_get", "wb_signed_op", "wb_u"}),
        "cg_sp_call_fix": (51, {"cg_get", "wb_signed_op", "wb_u"}),
        "cg_message_bytes": (35, {"cg_get", "wa_op", "cg_set"}),
        "cg_region_cursor_slot": (66, {"cg_get", "cg_save", "wa_const", "wa_op", "wc_load"}),
        "cg_owner_read_capacity": (62, {"cg_begin", "cg_end", "cg_get", "wa_const", "wa_op", "wc_load"}),
        "cg_region_publish_at": (71, {"cg_begin", "cg_end", "cg_get", "wa_load", "wa_op", "wa_store"}),
        "cg_set_array_anchor": (103, {"cg_get", "wa_const", "wa_op", "wc_store"}),
        "cg_copy_frame_prefix": (32, {"cg_canonical_address", "+cg_frame_prefix", "cg_get", "wa_const"}),
    }[name]
    assert set(receipt["known"]) == known
    known = {n.removeprefix("+") for n in known}
    # Match the preconditions of the fully checked callees, including
    # those reached through a wrapper or only on one branch.
    root = Path(__file__).resolve().parents[1] / "examples"
    compiler = {r["function"]: r for r in json.loads((root / "compiler.json").read_bytes())}
    rules = {r["function"]: r["requires"] for r in receipt["contracts"]["calls"]}
    required = {n for n in known if "contracts" in compiler[n]
                and any(r["function"] == n for r in json.loads((root / compiler[n]["contracts"]).read_bytes()))}
    if name in ("cg_region_cursor_slot", "cg_region_publish_at", "cg_set_array_anchor"):
        # The word offset is computed in the body. Its arithmetic
        # condition applies even though ww needs no answer table.
        required.add("ww")
    if name == "cg_owner_read_capacity":
        # Inline control reaches the event recorder.
        required.update(("cg_control", "cg_record"))
    assert set(rules) == required
    for callee, condition in rules.items():
        spec = json.loads((root / compiler[callee]["contracts"]).read_bytes())
        assert [r["requires"] for r in spec if r["function"] == callee] == [condition]
    if name == "cg_wire_add_i64":
        buffer_conditions(json.loads((folder / "capture.json").read_bytes()))
    if name == "cg_region_publish_at":
        # cg_begin appends a label and cg_end removes it. The composed
        # effect includes both, even when the final length is unchanged.
        effect = receipt["signature"]["emission"]
        assert 6 in effect["pushes"] and effect["pops"] == [6] and not effect["revises"]
        release = next(r for r in json.loads((folder / "capture.json").read_bytes())["functions"]
                       if r["function"] == "cg_end")
        assert release["emission"]["pops"] == [6] and not release["emission"]["revises"]
    if name in ("cg_sp_call_fix", "cg_region_cursor_slot", "cg_region_publish_at"):
        shared_prefixes()
    reject_body_uses(folder, count)
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    if name == "cg_message_bytes":
        literal_image(folder, receipt)
        private_copy(book)
    if name == "cg_owner_read_capacity":
        changed_rows(folder)
        frame_copies()
        examples(book, name, json.loads((folder / "capture.json").read_bytes()))
    else:
        examples(book, name)
    changes = {
        "cg_frame_tail_destination": [
            ("use the destination as the node index", "2003a7410674", "2002a7410674"),
            ("subtract the field offset", "42ea0010eb0e", "42eb0010eb0e"),
            ("allocate a narrow local on the wide path", "42fe002105", "42ff002105"),
            ("reuse the parent lifetime as the entry", "41336a4108", "41106a4108"),
            ("pass the parent entry as the construction", "411b6a4108", "41336a4108"),
        ],
        "cg_owner_read_capacity": [
            ("inspect a neighboring option", "2001419d0610fd1741e902", "2001419d0610fd1741ea02"),
            ("load the capacity instead of the mode", "420510ef0e", "420310ef0e"),
            ("compare with a different mode", "420510ea0e", "420410ea0e"),
            ("test for inequality", "42c60010eb0e", "42c70010eb0e"),
            ("result of the wrong width", "42fe00", "42ff00"),
            ("load a different image base", "420410ef0e", "420210ef0e"),
            ("record a nonzero operand", "21084100210c20084104", "21084101210c20084104"),
            ("record a different opcode", "21084105210c20084101", "21084106210c20084101"),
            ("emit a different opcode", "2107410521082007280214", "2107410621082007280214"),
            ("load a different capacity", "420310ef0e200210810f", "420210ef0e200210810f"),
        ],
        "cg_set_array_anchor": [
            ("load array kind as storage width", "41d8006a", "41c8006a"),
            ("initialize mode six", "42042108", "42062108"),
            ("identify the variable array as limited", "2903004201", "2903004202"),
            ("test for a single-byte variable array", "20074200", "20074201"),
            ("use two bytes for an empty variable array", "42012107", "42022107"),
            ("tag an empty variable array as limited", "42062108", "42052108"),
            ("skip dispatch for the default mode", "4206510d00", "4204510d00"),
            ("recognize a variable array as limited", "2903004202", "2903004201"),
            ("invert the limited-kind comparison", "290300420251450d00", "290300420252450d00"),
            ("reserve three words for the limited width", "42021a024042020240", "42021a024042030240"),
            ("use a four-byte word in wide mode", "42082106", "42042106"),
            ("use an eight-byte word in narrow mode", "42042106", "42082106"),
            ("leave the limited tag at its default", "42052108", "42042108"),
            ("give one-byte storage the two-byte tag", "42012108", "42022108"),
            ("give two-byte storage the one-byte tag", "42022108", "42012108"),
            ("give four-byte storage the default tag", "42032108", "42042108"),
            ("emit the anchor first", "0b20012002", "0b20012003"),
            ("copy the header into the anchor field", "0b2001200210e50e20012003", "0b2001200210e50e20012002"),
            ("write the anchor at word three", "420410f00e", "420310f00e"),
            ("emit the width as the tag", "200810ea0e", "200710ea0e"),
            ("overwrite the anchor with the tag", "420510f00e", "420410f00e"),
            ("add the width to the header", "10f00e2001200210e50e20012003", "10f00e2001200210e50e20012002"),
            ("emit the tag as the width", "200710ea0e", "200810ea0e"),
            ("subtract the width", "42ea0010eb0e", "42eb0010eb0e"),
            ("store the data address at word one", "420010f00e", "420110f00e"),
            ("start the length at one", "420010ea0e2001", "420110ea0e2001"),
            ("overwrite the data address with the length", "420110f00e", "420010f00e"),
            ("invert the variable flag", "520d002001", "510d002001"),
            ("clear the variable flag", "420110ea0e", "420010ea0e"),
            ("mark every fixed array variable", "420010ea0e0b", "420110ea0e0b"),
            ("store the variable flag at word two", "420310f00e", "420210f00e"),
        ],
        "cg_region_cursor_slot": [
            ("lose the fixed header", "0d0020002001", "0d0020004200"),
            ("load the first fixed word",
             "420210ef0e20000240024041ceb401410110fd172d0000450d0042fe002103",
             "420110ef0e20000240024041ceb401410110fd172d0000450d0042fe002103"),
            ("save the fixed wide cursor as i32", "42fe002103", "42ff002103"),
            ("save the fixed narrow cursor as i64", "42ff002103", "42fe002103"),
            ("load another dynamic word",
             "420210ef0e20000240024041ceb401410110fd172d0000450d0042fe002104",
             "420310ef0e20000240024041ceb401410110fd172d0000450d0042fe002104"),
            ("use the cursor as the header", "210320002001", "210320002003"),
            ("add two words", "42030240", "42020240"),
            ("use the narrow stride in wide mode", "42082106", "42042106"),
            ("subtract the header offset", "42ea0010eb0e", "42eb0010eb0e"),
            ("read the header instead of the cursor", "0b20002003", "0b20002001"),
            ("test bit one", "420110ea0e", "420210ea0e"),
            ("use a union instead of a mask", "42f10010eb0e", "42f20010eb0e"),
            ("replace the wide zero test", "41d000210b", "41d100210b"),
            ("replace the narrow zero test", "41c500210a", "41c600210a"),
            ("drop instead of selecting", "411b2109", "411a2109"),
            ("save the selected narrow cursor as i64", "42ff002107", "42fe002107"),
            ("return the header", "0b20020b", "0b20010b"),
        ],
        "cg_region_publish_at": [
            ("write through top", "024020002001", "024020002002"),
            ("write the slot value", "02402000200110e50e20002002", "02402000200110e50e20002001"),
            ("write to an adjacent word", "420010ee0e", "420810ee0e"),
            ("collect statistics on the heap flag", "41cfb401", "41d0b401"),
            ("test top in place of the cursor", "0d0020002001", "0d0020002002"),
            ("set instead of reading the global", "41232110", "41242110"),
            ("use the next global", "410a2110", "410b2110"),
            ("change the global comparison", "42cf0010eb0e", "42ce0010eb0e"),
            ("start a loop in place of a condition", "42cf0010eb0e20004204", "42cf0010eb0e20004203"),
            ("change the result type of the outer condition", "42c00010800f1a0b", "42c10010800f1a0b"),
            ("compare the cursor to itself", "0b20002002", "0b20002001"),
            ("load the second word",
             "42030240024041ceb401410110fd172d0000450d0042082104",
             "42020240024041ceb401410110fd172d0000450d0042082104"),
            ("use the short stride when loading a wide address", "42082104", "42042104"),
            ("change the maximum test", "42cb0010eb0e", "42cc0010eb0e"),
            ("write the maximum through top", "1a20002001", "1a20002002"),
            ("store the maximum in the first word",
             "42030240024041ceb401410110fd172d0000450d0042082106",
             "42010240024041ceb401410110fd172d0000450d0042082106"),
            ("use the long stride when storing a short address", "42042106", "42082106"),
            ("close the outer block whenever statistics are enabled", "10810f024041d0b401", "10810f024041cfb401"),
        ],
        "cg_copy_frame_prefix": [
            ("replace the initial type with the negative sentinel", "200310d70e", "427f10d70e"),
            ("copy an empty prefix only", "200d420052", "200d420051"),
            ("fetch the source first", "200410e50e", "200510e50e"),
            ("fetch the destination twice", "200510e50e", "200410e50e"),
            ("use the destination as the canonical size", "200d108f1020022005", "2004108f1020022005"),
            ("use the source as the canonical size", "200d108f10200241", "2005108f10200241"),
            ("load the source in place of the size", "200d10ea0e", "200510ea0e"),
            ("drop one byte of memory.copy", "418487054104fc0a", "418487054103fc0a"),
        ],
        "cg_message_bytes": [
            ("write the initial cursor", "02402000200110e50e", "02402000200110e60e"),
            ("read the first object for data", "2002411010fd17410810fd17", "2000411010fd17410810fd17"),
            ("move the length field", "29030010e50e20002002411010fd174108", "29030010e50e20002002411010fd174104"),
            ("read the neighboring four bytes", "41848705", "41858705"),
            ("copy only three literal bytes", "4104fc0a0000", "4103fc0a0000"),
            ("lose the second cursor", "0b20002001", "0b20004200"),
            ("use data again instead of length", "200110e50e20002002411010fd1741086a", "200110e50e20002002411010fd1741006a"),
            ("emit to a neighboring field", "41056a410410fd17410410fd1728020042ea00", "41066a410410fd17410410fd1728020042ea00"),
            ("change addition to subtraction", "42ea0010eb0e", "42eb0010eb0e"),
            ("read instead of saving the advanced cursor", "10e60e0b", "10e50e0b"),
        ],
        "cg_index_add_scaled": [
            ("read the scale as the index", "200110e50e", "200210e50e"),
            ("skip scaling in wide mode", "0d0042a701", "0d0242a701"),
            ("emit another conversion", "41a7012105", "41a6012105"),
            ("scale by the slot number", "200210b50f", "200110b50f"),
            ("subtract instead of adding", "42ea0010eb0e", "42eb0010eb0e"),
        ],
        "cg_publish_header": [
            ("inspect a different helper", "02402000419d0610fd1741cc03", "02402000419d0610fd1741c403"),
            ("publish only with a missing helper", "530d002000", "590d002000"),
            ("test a neighboring option", "41eb026a", "41ec026a"),
            ("read the word as a header slot", "200210e50e", "200310e50e"),
            ("change the control word", "20054204", "20054205"),
            ("invert the offset test", "520d004208", "510d004208"),
            ("use a different wide offset", "42082104", "42092104"),
        ],
        "cg_sp_resolve_params": [
            ("ignore the checked bit", "41ff0171", "41fe0171"),
            ("read the previous helper", "419c036a", "4194036a"),
            ("invert resolver availability", "530d002001", "590d002001"),
            ("start with the second parameter", "420010e50e", "420110e50e"),
            ("write the first result to slot one", "420010e60e", "420110e60e"),
            ("read the first slot twice", "420110e50e", "420010e50e"),
            ("overwrite the first slot", "420110e60e", "420010e60e"),
        ],
        "cg_resolve_location": [
            ("look up the previous helper", "419c036a", "4194036a"),
            ("reverse the resolver test", "590d002002", "530d002002"),
            ("discard the original location", "20022103", "42002103"),
            ("resolve slot zero", "200210e50e", "420010e50e"),
            ("save a narrow location in wide mode", "42fe002104", "42ff002104"),
            ("save a wide location in narrow mode", "42ff002104", "42fe002104"),
        ],
        "cg_temporary": [
            ("invert the length-storage test", "51054100", "52054100"),
            ("request eleven relative bytes", "420a2104", "420b2104"),
            ("change the minimum-size test", "20044201", "20044202"),
            ("reserve nothing for an empty type", "42012104", "42002104"),
            ("read the next type field as alignment", "41c0006a", "41c8006a"),
            ("compute the address from the type id", "200410850f", "200210850f"),
            ("save a narrow pointer in wide mode", "42fe002105", "42ff002105"),
            ("save a wide pointer in narrow mode", "42ff002105", "42fe002105"),
        ],
        "cg_wire_add_i64": [
            ("read the amount as a slot", "200110e50e", "200210e50e"),
            ("encode the accumulator index", "2002210d", "2001210d"),
            ("reverse the lower boundary", "530d00200d", "590d00200d"),
            ("accept 64 in one byte", "42c00059", "42c10059"),
            ("clear the low bit of small values", "42ff0083", "42fe0083"),
            ("change the long constant opcode", "41c200200d", "41c300200d"),
            ("emit a different arithmetic instruction", "41fc002105", "41fd002105"),
            ("write the result to the amount slot", "200110e60e", "200210e60e"),
        ],
        "wB_slice_repoint": [
            ("use pointer zero in wide mode", "0d0020002001", "0d0020004200"),
            ("change the wide instruction prefix", "41fd012104", "41fc012104"),
            ("change the lane operation", "421e10c913", "421f10c913"),
            ("change the mask opcode", "41c200428080808070", "418301428080808070"),
            ("merge instead of masking", "4183012104", "4184012104"),
            ("use pointer zero in narrow mode", "0b20002001", "0b20004200"),
            ("sign-extend the new pointer", "41ad012104", "41ac012104"),
            ("mask instead of merging", "4184012104", "4183012104"),
        ],
        "cg_sp_call_fix": [
            ("read slot one instead of slot zero", "420010e50e", "420110e50e"),
            ("use h as the path", "200210e50e", "200310e50e"),
            ("use l in place of h", "200310e50e", "200410e50e"),
            ("use the path in place of l", "200410e50e", "200210e50e"),
            ("invert the previous-span test", "2005420053", "2005420059"),
            ("invert the absent sentinel test", "520d004200", "510d004200"),
            ("encode one for a missing span", "42002109", "42012109"),
            ("invert the current-span test", "2006420053", "2006420059"),
            ("read the new span as the diagnostic position", "200810e50e", "200610e50e"),
            ("use the unchecked helper for a checked call", "41d4046a", "41fc036a"),
            ("use the checked helper for an unchecked call", "41fc036a", "41d4046a"),
        ],
    }
    staged = {"cg_sp_resolve_params", "cg_sp_call_fix", "cg_message_bytes",
              "cg_region_cursor_slot", "cg_region_publish_at", "cg_owner_read_capacity",
              "cg_set_array_anchor", "cg_copy_frame_prefix"}
    goal = "BACKEND.same" if name in staged else "BACKEND.ran"
    edits = changes[name]
    # Each quotation of the anchor includes all six dispatch branches.
    # Elaborate at most eight edits alongside the original at a time.
    batch = 8 if name == "cg_set_array_anchor" else len(edits)
    for start in range(0, len(edits), batch):
        reject_wasm(folder, receipt, edits[start:start + batch], goal=goal)
