"""Follow record addresses through small Wasm bodies, by hand and at random."""

from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import binary
from trusted.layout import PAGE_PREFIX, PAGE_RETURN
from trusted.reach import WIDTH, stays_inside

I32, I64 = binary.I32, binary.I64
# Two records of 40 and 24 bytes, then an integer. The machine lists the second one from offset 40.
SIZES = {0: 40, 1: 24}
PARAMS = bytes([I32, I32, I64])
# Locals behind the parameters.
LOCALS = [I32, I32, I64]
GET, SET, TEE, ADD, DROP, END, ELSE = (bytes([op]) for op in (0x20, 0x21, 0x22, 0x6a, 0x1a, 0x0b, 0x05))
A, B, V, P, Q = (bytes([i]) for i in range(5))
LOAD, STORE = b"\x29\x03", b"\x37\x03"  # i64
BLOCK, LOOP, IF = b"\x02\x40", b"\x03\x40", b"\x04\x40"
TEST = GET + V + b"\x50"  # i64.eqz
CALL = b"\x10\x01"


def at(n):
    return b"\x41" + bytes([n]) if n < 64 else b"\x41" + bytes([n & 127 | 128, n >> 7])


def module(code, helper=END, results=b""):
    """Function 0 with the given body, and function 1 with an address and a result."""
    m = binary.Module(b"", types=[(PARAMS, b""), (bytes([I32]), results)], functions=[0, 1], memory=(1, None),
                      globals=[(I32, True, 0)] * 12)
    for body, types in ((code + END, [*PARAMS, *LOCALS]), (helper, [I32, I32])):
        start = len(m.data)
        m.data += body
        m.bodies.append(binary.Body(types, [], start, start, len(m.data)))
    for i in range(2):
        binary.validate(m, i)
    return m


def load(offset):
    return LOAD + bytes([offset]) + DROP


def verdict(m, entered=(0, 1), no_channels=True, returned=()):
    try:
        stays_inside(m, 0, SIZES, set(entered), no_channels, returned)
    except ValueError as error:
        return str(error).split(": ", 1)[1]
    return None


LEAVES, MOVED = "a load or a store leaves its record", "an address leaves its record"
NUMBER, FREE = "an address is used as a number", "an address is moved by a number that is no constant"
CASES = [
    ("last field", GET + A + load(32), None),
    ("field of the next record", GET + A + load(40), LEAVES),
    ("half a field behind the end", GET + A + load(36), LEAVES),
    ("last field of the second record", GET + B + load(16), None),
    ("behind the second record", GET + B + load(24), LEAVES),
    ("a store in the next record", GET + A + GET + V + STORE + b"\x28", LEAVES),
    ("a moved address", GET + A + at(24) + ADD + load(8), None),
    ("the other order", at(24) + GET + A + ADD + load(8), None),
    ("a moved address and an offset", GET + A + at(24) + ADD + load(16), LEAVES),
    ("moved twice", GET + A + at(24) + ADD + at(12) + ADD + DROP, None),
    ("moved over the end", GET + A + at(24) + ADD + at(16) + ADD + DROP, MOVED),
    ("moved back", GET + A + b"\x41\x78" + ADD + DROP, FREE),
    ("moved by a value", GET + A + GET + V + b"\xa7" + ADD + DROP, FREE),
    ("two addresses added", GET + A + GET + B + ADD + DROP, FREE),
    ("subtracted", GET + A + at(8) + b"\x6b" + DROP, NUMBER),
    ("compared by order", GET + A + GET + B + b"\x49" + DROP, NUMBER),
    ("compared for equality", GET + A + GET + B + b"\x46" + DROP, None),
    ("tested", GET + A + IF + END, NUMBER),
    ("selected", GET + A + GET + B + TEST + b"\x1b" + DROP, NUMBER),
    ("widened", GET + A + b"\xad" + DROP, NUMBER),
    ("stored", GET + A + GET + A + b"\x36\x02\x00", NUMBER),
    ("copied from memory", GET + A + GET + B + at(24) + b"\xfc\x0a\x00\x00", NUMBER),
    ("kept in a local", GET + A + at(16) + ADD + TEE + P + load(16) + GET + P + load(16), None),
    ("kept in a local, behind the end", GET + A + at(16) + ADD + SET + P + GET + P + load(24), LEAVES),
    ("a local used again", GET + A + SET + P + GET + B + SET + P + GET + P + load(16), None),
    ("the wrong record in a local", GET + A + SET + P + GET + B + SET + P + GET + P + load(24), LEAVES),
    ("one of two records", GET + A + SET + P + TEST + IF + GET + B + SET + P + END + GET + P + load(24), LEAVES),
    ("a field that both have", GET + A + SET + P + TEST + IF + GET + B + SET + P + END + GET + P + load(16), None),
    ("the other way", TEST + IF + GET + A + SET + P + ELSE + GET + B + SET + P + END + GET + P + load(24), LEAVES),
    ("an address or a number", TEST + IF + GET + A + SET + P + END + GET + P + load(40), LEAVES),
    ("an address or a number, compared", TEST + IF + GET + A + SET + P + END + GET + P + at(1) + b"\x49" + DROP, NUMBER),
    ("behind a branch", BLOCK + GET + B + SET + P + TEST + b"\x0d\x00" + GET + A + SET + P + END + GET + P + load(24), LEAVES),
    ("never run", BLOCK + b"\x0c\x00" + GET + A + load(40) + END, None),
    ("as the result of a block", b"\x02\x7f" + GET + A + END + load(40), LEAVES),
    ("as the result of a branch", b"\x02\x7f" + GET + A + TEST + b"\x0d\x00" + DROP + GET + B + END + load(24), LEAVES),
    ("as the result of a condition", TEST + b"\x04\x7f" + GET + B + ELSE + GET + A + END + load(24), LEAVES),
    ("moved in a loop", GET + A + SET + P + LOOP + GET + P + at(8) + ADD + SET + P + TEST + b"\x0d\x00" + END, MOVED),
    ("exchanged in a loop", GET + A + SET + P + GET + B + SET + Q + LOOP + GET + Q + load(24) + GET + A + SET + Q
     + TEST + b"\x0d\x00" + END, LEAVES),
    ("behind a loop", LOOP + END + GET + A + load(40), LEAVES),
    ("behind a loop with a way back", LOOP + TEST + b"\x0d\x00" + END + GET + A + load(40), LEAVES),
    ("behind a loop that never ends", LOOP + b"\x0c\x00" + END + GET + A + load(40), None),
    ("changed in a loop", GET + B + SET + P + LOOP + GET + A + SET + P + END + GET + P + load(32), None),
    ("as the result of a loop", b"\x03\x7f" + GET + A + END + load(40), LEAVES),
    ("saved in a global", GET + A + b"\x24\x00", NUMBER),
]
FIELD = GET + A + LOAD + b"\x20" + DROP + END
RESOLVER = PAGE_PREFIX + PAGE_RETURN + GET + A + END
HELPERS = [
    ("a field in a helper", GET + A + CALL, FIELD, b"", {}, None),
    ("a helper with the other record", GET + B + CALL, FIELD, b"", {}, LEAVES),
    ("a moved argument", GET + A + at(8) + ADD + CALL, FIELD, b"", {}, LEAVES),
    ("a helper that the machine never runs", GET + B + CALL, FIELD, b"", {"entered": (0,)}, None),
    ("a returned address", GET + A + CALL + load(40), GET + A + END, bytes([I32]), {}, LEAVES),
    ("an address returned early", GET + A + CALL + load(40), GET + A + b"\x0f" + END, bytes([I32]), {}, LEAVES),
    ("an address returned behind a loop", GET + A + CALL + load(40), LOOP + END + GET + A + END, bytes([I32]), {}, LEAVES),
    ("a helper with a loop", GET + B + CALL, LOOP + END + FIELD, b"", {}, LEAVES),
    ("two calls", GET + A + CALL + load(32) + GET + B + CALL + load(16), GET + A + END, bytes([I32]), {}, None),
    # The page resolver compares its argument with the mapped pages and gives it back if there are none.
    ("the page resolver", GET + A + CALL + load(32), RESOLVER, bytes([I32]), {"returned": (1,)}, None),
    ("a field behind the page resolver", GET + A + CALL + load(40), RESOLVER, bytes([I32]), {"returned": (1,)}, LEAVES),
    ("another function with that code", GET + A + CALL + load(32), RESOLVER, bytes([I32]), {}, NUMBER),
    ("a resolver without a result", GET + A + CALL, FIELD, b"", {"returned": (1,)}, "expected one address to give back"),
    # The search through the forwarded arrays starts at global 11.
    ("no forwarded array", GET + A + CALL, b"\x23\x0b" + IF + GET + A + at(9) + b"\x49" + DROP + END + END, b"", {}, NUMBER),
    ("an empty list", GET + A + CALL, BLOCK + b"\x23\x0b\x45\x0d\x00" + GET + A + at(9) + b"\x49" + DROP + END + END, b"", {}, None),
    ("a list", GET + A + CALL, BLOCK + b"\x23\x0b\x45\x0d\x00" + GET + A + at(9) + b"\x49" + DROP + END + END, b"",
     {"no_channels": False}, NUMBER),
    ("another global", GET + A + CALL, BLOCK + b"\x23\x0a\x45\x0d\x00" + GET + A + at(9) + b"\x49" + DROP + END + END, b"", {}, NUMBER),
]


def program(choose, depth=0):
    """Random moves of addresses between the locals."""
    code = b""
    for _ in range(choose.randrange(1, 5)):
        kind = choose.randrange(4 if depth < 3 else 3)
        source, target = (bytes([choose.choice((0, 1, 3, 4))]) for _ in range(2))
        if kind == 0:
            code += GET + source + SET + target
        elif kind == 1:
            code += GET + source + at(choose.choice((4, 8, 16))) + ADD + SET + target
        elif kind == 2:
            code += GET + source + load(choose.choice((0, 8, 16, 24, 32)))
        else:
            inside, other = (program(choose, depth + 1) for _ in range(2))
            leave = TEST + b"\x0d\x00"
            code += choose.choice((TEST + IF + inside + END, TEST + IF + inside + ELSE + other + END,
                                   BLOCK + inside + leave + other + END, LOOP + inside + leave + END,
                                   LOOP + inside + leave + other + END))
    return code


def runs(code):
    """All ways through a program, as an independent model. True if each address stays in its record."""
    places = [(0, 0), (1, 0), None, (0, 0), (1, 0)]

    def distinct(states):
        return [list(s) for s in {tuple(s) for s in states}]

    def run(i, states):
        """The states behind the instructions from i to the end of their block, and those of the branches out of it."""
        states, left = [list(s) for s in states], []
        while True:
            op = code[i:i + 1]
            if op in (END, ELSE):
                return i, states, left
            if code[i:].startswith(TEST):
                i += len(TEST)
                if code[i:i + 2] == b"\x0d\x00":
                    left += [list(s) for s in states]
                    i += 2
                    continue
                j, *yes = run(i + 2, states)
                if code[j:j + 1] == ELSE:
                    j, *no = run(j + 1, states)
                else:
                    no = [states]
                i, states = j + 1, sum(yes + no, [])
            elif code[i:i + 2] == BLOCK:
                j, states, out = run(i + 2, states)
                i, states = j + 1, states + out
            elif code[i:i + 2] == LOOP:
                # Go round until no new state comes back.
                while True:
                    j, behind, back = run(i + 2, states)
                    if len(distinct(states + back)) == len(distinct(states)):
                        break
                    states = distinct(states + back)
                i, states = j + 1, behind
            else:
                source, moved, i = code[i + 1], 0, i + 2
                if code[i:i + 1] == b"\x41":
                    moved, i = code[i + 1], i + 3
                values = [(s[source][0], s[source][1] + moved) for s in states]
                offset = code[i + 2] + 8 if code[i:i + 2] == LOAD else 1
                if any(place + offset > SIZES[r] for r, place in values):
                    raise ValueError
                if code[i:i + 1] == SET:
                    for s, value in zip(states, values):
                        s[code[i + 1]] = value
                    i += 2
                else:
                    i += 4
            states = distinct(states)

    try:
        run(0, [places])
    except ValueError:
        return False
    return True


def check(count=4000):
    for label, code, why in CASES:
        assert verdict(module(code)) == why, (label, verdict(module(code)))
    for label, code, helper, results, options, why in HELPERS:
        found = verdict(module(code, helper, results), **options)
        assert found == why, (label, found)
    # A load reads as many bytes as its width.
    for op, width in WIDTH.items():
        value = b"" if op < 0x36 else {I32: b"\x41\x00", I64: b"\x42\x00", binary.F32: b"\x43" + bytes(4),
                                       binary.F64: b"\x44" + bytes(8)}[binary.ACCESS[op][0]]
        for offset, why in ((24 - width, None), (25 - width, LEAVES)):
            code = GET + B + value + bytes([op, 0, offset]) + (DROP if op < 0x36 else b"")
            assert verdict(module(code)) == why, (hex(op), offset)
    choose, kept = random.Random(7), 0
    for _ in range(count):
        code = GET + A + SET + P + GET + B + SET + Q + program(choose)
        inside = runs(code + END)
        kept += inside
        # The check looks at each local alone. That is exact for these programs.
        assert (verdict(module(code)) is None) == inside, (code.hex(), verdict(module(code)))
    assert count // 10 < kept < count * 9 // 10, kept
    print("Followed the addresses of", len(CASES) + len(HELPERS) + 2 * len(WIDTH), "small bodies and", count, "random ones")


if __name__ == "__main__":
    check()
