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
        self.events = table((11, 12))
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
            self.events = table((self.serial, 9), (12, 13))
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


def examples(book, name):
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
    }[name]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 50000))
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == (expected is not None), (count, good.pretty())
            if expected is not None:
                for checked in (False, True):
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


def shared_prefixes():
    """A later key uses both the earlier result and its buffer."""
    import proof_paths as paths
    from proof_terms import Term

    literal = paths.constant_bits(255, 64)
    prefix = Term("Bits_3a_truncate", (Term("#", (64,)), literal))
    for _ in range(12):
        prefix = Term(".Semantics_3a_Pair", (prefix, prefix))
    normal = paths.full_width(prefix)
    for _ in range(12):
        left, right = normal.args
        assert left is right
        normal = left
    assert normal == literal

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
    }[name]
    assert set(receipt["known"]) == known
    # Match the preconditions of the fully checked callees, including
    # those reached through a wrapper or only on one branch.
    root = Path(__file__).resolve().parents[1] / "examples"
    compiler = {r["function"]: r for r in json.loads((root / "compiler.json").read_bytes())}
    rules = {r["function"]: r["requires"] for r in receipt["contracts"]["calls"]}
    required = {n for n in known if "contracts" in compiler[n]
                and any(r["function"] == n for r in json.loads((root / compiler[n]["contracts"]).read_bytes()))}
    assert set(rules) == required
    for callee, condition in rules.items():
        spec = json.loads((root / compiler[callee]["contracts"]).read_bytes())
        assert [r["requires"] for r in spec if r["function"] == callee] == [condition]
    if name == "cg_wire_add_i64":
        buffer_conditions(json.loads((folder / "capture.json").read_bytes()))
    if name == "cg_sp_call_fix":
        shared_prefixes()
    reject_body_uses(folder, count)
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    if name == "cg_message_bytes":
        literal_image(folder, receipt)
        private_copy(book)
    examples(book, name)
    changes = {
        "cg_frame_tail_destination": [
            ("use the destination as the node index", "2003a7410674", "2002a7410674"),
            ("subtract the field offset", "42ea0010eb0e", "42eb0010eb0e"),
            ("allocate a narrow local on the wide path", "42fe002105", "42ff002105"),
            ("reuse the parent lifetime as the entry", "41336a4108", "41106a4108"),
            ("pass the parent entry as the construction", "411b6a4108", "41336a4108"),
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
    goal = "BACKEND.same" if name in ("cg_sp_resolve_params", "cg_sp_call_fix", "cg_message_bytes") else "BACKEND.ran"
    reject_wasm(folder, receipt, changes[name], goal=goal)
