"""Keep the addresses of several written records apart in the compiled code.

The machine lists the fields of all written records one after the other. An
address that runs over the end of one record would reach the fields of the
next one there. In memory something else can follow the record. So each
address that the code computes from a record parameter has to stay in it.

The walk takes both ways of a condition, unless it compares a constant with
zero. This leaves out the search through the forwarded arrays, whose list
is empty in every statement about such a function. An address may only be moved
by a constant, used by a load or a store, compared for equality, copied,
dropped, or passed to a function. The walk enters the functions that the
machine enters. The machine never runs another call, such as the one that
makes a full array larger: the statement assumes that there is room. The
page resolver gives its argument back, since the statement assumes that no
page is mapped. Every other use of an address is refused.
"""

from dataclasses import dataclass

from .binary import ACCESS, I32, NUMBERS, PLAIN, Bytes

ADD = 0x6a  # i32.add
# i32.eqz, i32.eq and i32.ne. Two addresses inside records that do not
# overlap are equal in the list exactly when they are equal in memory.
SAME = (0x45, 0x46, 0x47)
CHANNELS = 11  # the global that holds the list of forwarded arrays
# The bytes that a load or a store touches, by opcode.
WIDTH = dict(zip(range(0x28, 0x3f), (4, 8, 4, 8, 1, 1, 2, 2, 1, 1, 2, 2, 4, 4, 4, 8, 4, 8, 1, 2, 1, 2, 4)))
assert WIDTH.keys() == ACCESS.keys()


def refuse(ok, why):
    if not ok:
        raise ValueError(f"addresses of several written records: {why}")


# A value is a constant, None for any other number, or a set of addresses.
# An address is a pair of a record and an offset. The set also holds None
# if the value can be a number.
def merged(a, b):
    if a == b:
        return a
    if not isinstance(a, frozenset) and not isinstance(b, frozenset):
        return None
    return frozenset().union(*(v if isinstance(v, frozenset) else {None} for v in (a, b)))


def joined(a, b):
    """The locals behind two ways. None stands for a way that is never taken."""
    if a is None or b is None:
        return b if a is None else a
    return [merged(*pair) for pair in zip(a, b)]


def behind(state, values):
    return None if state is None else state + values


@dataclass
class Block:
    op: int
    params: bytes
    results: bytes
    height: int
    start: list | None  # the locals in front of it
    key: tuple  # of a loop, in the list of known locals
    end: list | None = None  # the locals and the results of the branches to its end


def stays_inside(m, index, records, entered, no_channels, returned=frozenset()):
    """Check validated bodies, starting at one function.

    `records` gives the size in bytes of the record behind each address
    parameter, and `entered` the functions whose calls the machine runs.
    `no_channels` tells whether the statement assumes no forwarded array.
    A call of a function in `returned` gives back its only argument.
    """
    params = m.signature(index)[0]
    refuse(all(i < len(params) and params[i] == I32 and size > 0 for i, size in records.items()), "expected a Wasm32 address")
    start = index, tuple(frozenset({(i, 0)}) if i in records else None for i in range(len(params)))
    # A function is visited for each list of arguments. `known` holds its
    # results at -1, and the locals in front of each of its loops. They only
    # grow, and an address has finitely many places, so this ends.
    known, visits, before = {}, [start], None
    while (known, len(visits)) != before:
        before = dict(known), len(visits)
        for visit in visits:
            Walk(m, visit, records, entered, no_channels, returned, known, visits).run()


class Walk:
    """Visits each instruction of one function once, for one list of arguments."""

    def __init__(self, m, visit, records, entered, no_channels, returned, known, visits):
        self.m, self.visit, self.records, self.entered = m, visit, records, entered
        self.no_channels, self.returned, self.known, self.visits = no_channels, returned, known, visits
        index, values = visit
        self.body = m.bodies[index - len(m.imports)]
        self.reader = Bytes(m.data, self.body.code, self.body.end)
        # The other locals start at zero. This only matters for numbers.
        self.locals = [*values, *[None] * (len(self.body.locals) - len(values))]
        self.stack = []
        self.blocks = [Block(0x02, b"", m.signature(index)[1], 0, None, ())]

    def pop(self):
        # The rest of a block behind a branch never runs and can lack operands.
        return self.stack.pop() if len(self.stack) > self.blocks[-1].height else None

    def numbers(self, count):
        for _ in range(count):
            refuse(not isinstance(self.pop(), frozenset), "an address is used as a number")

    def push(self, count):
        self.stack.extend([None] * count)

    def dead(self):
        del self.stack[self.blocks[-1].height:]
        self.locals = None

    def note(self, key, values):
        self.known[key] = joined(self.known.get(key), values)

    def signature(self):
        r = self.reader
        first = r.data[r.at]
        if first == 0x40 or first in NUMBERS:
            r.byte()
            return b"", b"" if first == 0x40 else bytes([first])
        return self.m.types[r.leb(33, signed=True)]

    def branch(self, block):
        if block.op == 0x03:
            self.numbers(len(block.params))
            self.push(len(block.params))
            self.note(block.key, self.locals)
        else:
            self.finish(block)

    def finish(self, block):
        """Go on behind the block."""
        values = [self.pop() for _ in block.results][::-1]
        self.stack.extend(values)
        block.end = joined(block.end, behind(self.locals, values))

    def add(self):
        amount, base = self.pop(), self.pop()
        if isinstance(amount, frozenset):
            amount, base = base, amount
        if not isinstance(base, frozenset):
            return None
        refuse(isinstance(amount, int) and amount >= 0, "an address is moved by a number that is no constant")
        moved = frozenset(place and (place[0], place[1] + amount) for place in base)
        refuse(all(at < self.records[i] for i, at in moved - {None}), "an address leaves its record")
        return moved

    def access(self, op):
        self.reader.leb(32)
        offset = self.reader.leb(32)
        if op >= 0x36:
            self.numbers(1)
        base = self.pop()
        if isinstance(base, frozenset):
            refuse(all(at + offset + WIDTH[op] <= self.records[i] for i, at in base - {None}),
                   "a load or a store leaves its record")
        if op < 0x36:
            self.push(1)

    def call(self):
        called = self.reader.leb(32)
        params, results = self.m.signature(called)
        values = [self.pop() for _ in params][::-1]
        if called in self.returned:
            refuse(len(values) == len(results) == 1, "expected one address to give back")
            self.stack += values
            return
        visit = called, tuple(values)
        if called in self.entered and self.locals is not None and visit not in self.visits:
            self.visits.append(visit)
        self.stack.extend(self.known.get((visit, -1)) or [None] * len(results))

    def open(self, op):
        key = self.visit, self.reader.at
        params, results = self.signature()
        self.numbers(len(params) + (op == 0x04))
        if op == 0x03 and self.locals is not None:
            self.note(key, self.locals)
            self.locals = self.known[key]
        self.blocks.append(Block(op, params, results, len(self.stack), self.locals, key))
        self.push(len(params))

    def close(self, op):
        # Only a branch goes back to the start of a loop. Its end leaves it.
        self.finish(self.blocks[-1])
        block = self.blocks.pop()
        del self.stack[block.height:]
        if op == 0x05:
            self.locals = block.start
            self.blocks.append(Block(op, block.params, block.results, block.height, None, (), block.end))
            self.push(len(block.params))
            return
        if block.op == 0x04:
            # A condition without an else can also pass by.
            block.end = joined(block.end, behind(block.start, [None] * len(block.results)))
        count = len(self.body.locals)
        if block.end is None:
            self.locals = None
            self.push(len(block.results))
        else:
            self.locals = block.end[:count]
            self.stack.extend(block.end[count:])
            if not self.blocks:
                self.note((self.visit, -1), block.end[count:])

    def run(self):
        r = self.reader
        while self.blocks:
            op = r.byte()
            if op == ADD:
                self.stack.append(self.add())
            elif op in SAME:
                values = [self.pop() for _ in PLAIN[op][0]]
                self.stack.append(int(not values[0]) if op == 0x45 and isinstance(values[0], int) else None)
            elif op in PLAIN:
                operands, results = PLAIN[op]
                self.numbers(len(operands))
                self.push(len(results))
            elif op == 0x20:
                i = r.leb(32)
                self.stack.append(None if self.locals is None else self.locals[i])
            elif op in (0x21, 0x22):
                i, value = r.leb(32), self.pop()
                if self.locals is not None:
                    self.locals = [*self.locals[:i], value, *self.locals[i + 1:]]
                if op == 0x22:
                    self.stack.append(value)
            elif op == 0x23:
                self.stack.append(0 if r.leb(32) == CHANNELS and self.no_channels else None)
            elif op == 0x24:
                r.leb(32)
                self.numbers(1)
            elif op in ACCESS:
                self.access(op)
            elif op == 0x41:
                self.stack.append(r.leb(32, signed=True))
            elif op == 0x42:
                r.leb(64, signed=True)
                self.push(1)
            elif op in (0x43, 0x44):
                for _ in range(4 if op == 0x43 else 8):
                    r.byte()
                self.push(1)
            elif op in (0x02, 0x03, 0x04):
                self.open(op)
            elif op in (0x05, 0x0b):
                self.close(op)
            elif op in (0x0c, 0x0d):
                target = self.blocks[-1 - r.leb(32)]
                taken = 1 if op == 0x0c else self.pop()
                refuse(not isinstance(taken, frozenset), "an address is used as a number")
                if taken != 0:
                    self.branch(target)
                if taken:
                    self.dead()
            elif op in (0x00, 0x0f):
                if op == 0x0f:
                    self.branch(self.blocks[0])
                self.dead()
            elif op == 0x10:
                self.call()
            elif op == 0x1a:
                self.pop()
            elif op == 0x1b:
                self.numbers(3)
                self.push(1)
            elif op in (0x3f, 0x40):
                r.byte()
                if op == 0x40:
                    self.numbers(1)
                self.push(1)
            elif op == 0xfc:
                kind = r.leb(32)
                refuse(kind in (10, 11), "unsupported instruction")
                r.byte()
                if kind == 10:
                    r.byte()
                self.numbers(3)
            else:
                refuse(op == 0x01, f"unsupported instruction {op:02x}")
        r.done()
