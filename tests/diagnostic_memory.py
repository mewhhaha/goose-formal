"""Path checks on the linked Wasm bytes in one sparse, symbolic linear memory.

This is an independent test interpreter, outside the trusted checker. Unknown
bytes are distinct variables, even in scratch. Only copy, store and equality
of identical expressions are supported on them. Never choose a branch by
assuming that two different variables have different values.
"""
from dataclasses import replace

from trusted import binary

MASK = 2**32 - 1


def signed(x, bits):
    sign = 1 << (bits - 1)
    return (x ^ sign) - sign


def arithmetic(op, a, b):
    if op == 0x71 and isinstance(a, tuple) and len(a) == 1 and b == 255:
        return a  # i32.load8_u already zero extends
    if op in (0x46, 0x47, 0x51, 0x52) and a == b:
        return int(op in (0x46, 0x51))
    assert type(a) is type(b) is int, (hex(op), a, b)
    if 0x46 <= op <= 0x5a:
        bits, test = (32, op - 0x46) if op < 0x51 else (64, op - 0x51)
        if test >= 2 and not test % 2:
            a, b = signed(a, bits), signed(b, bits)
        return int((a == b, a != b, a < b, a < b, a > b, a > b,
                    a <= b, a <= b, a >= b, a >= b)[test])
    bits, code = (32, op - 0x6a) if op < 0x7c else (64, op - 0x7c)
    shift = b % bits
    return {0: a + b, 1: a - b, 2: a * b, 7: a & b, 8: a | b, 9: a ^ b,
            10: a << shift, 11: signed(a, bits) >> shift, 12: a >> shift}[code] % (1 << bits)


def decode(r):
    sequence = []
    while True:
        op = r.byte()
        if op in (5, 11):
            return sequence, op
        arg = None
        if op in (2, 3, 4):
            kind = r.byte()
            yes, end = decode(r)
            no = []
            if end == 5:
                assert op == 4
                no, end = decode(r)
                assert end == 11
            arg = kind, yes, no
        elif op in (12, 13, 16, 32, 33, 34, 35, 36):
            arg = r.leb(32)
        elif op in (65, 66):
            bits = 32 if op == 65 else 64
            arg = r.leb(bits, signed=True) % (1 << bits)
        elif 0x28 <= op <= 0x3e:
            r.leb(32)
            arg = r.leb(32)
        elif op == 0xfc:
            arg = r.leb(32)
            assert arg in (10, 11) and r.byte() == 0 and (arg == 11 or r.byte() == 0)
        elif op in (0x3f, 0x40):
            assert r.byte() == 0
        else:
            assert op in (0, 15, 26, 27) or 0x45 <= op <= 0xc4, hex(op)
        sequence.append((op, arg))


class Machine:
    def __init__(self, module, chain, image):
        self.module, self.chain = module, chain
        self.globals = [x for _, _, x in module.globals]
        self.origin = self.globals[0]
        self.mem, self.code, self.calls = {}, {}, []
        self.remaining = 100000
        self.size = module.memory[0] * 65536
        self.image = image

    def region(self, at, n):
        if not (0 <= at <= at + n <= self.size):
            raise IndexError("out of bounds")
        return range(at, at + n)

    def read(self, at, n):
        return tuple(self.mem.get(i, self.image.get(i, ('initial', i))) for i in self.region(at, n))

    def load(self, at, n=4):
        xs = self.read(at, n)
        return int.from_bytes(xs, 'little') if all(type(x) is int for x in xs) else xs

    def put(self, at, x, n=4):
        data = (x % (1 << (8*n))).to_bytes(n, 'little') if type(x) is int else x
        assert len(data) == n
        self.mem.update(zip(self.region(at, n), data))

    def call(self, index, args):
        m = self.module
        if index < len(m.imports):
            assert m.imports[index][1] == b'abort'
            raise ValueError('compiler abort')
        body = m.bodies[index - len(m.imports)]
        if index not in self.code:
            binary.validate(m, index)
            r = binary.Bytes(m.data, body.code, body.end)
            self.code[index], end = decode(r)
            assert end == 11
            r.done()
        params, results = m.signature(index)
        assert len(args) == len(params)
        frame = list(args) + [0] * (len(body.locals) - len(params))
        stack = []
        before = self.globals.copy()
        if index in self.chain:
            self.calls.append((index, tuple(args), before[0], before[3]))
            saved = self.read(self.origin, before[0] - self.origin)
        assert self.run(self.code[index], frame, stack) is None
        assert len(stack) == len(results)
        if index in self.chain:
            assert self.globals == before, ('returned globals', index, self.globals, before)
            assert saved == self.read(self.origin, before[0] - self.origin), ('caller frame', index)
        return stack

    def run(self, code, frame, stack):
        pop = stack.pop
        for op, arg in code:
            self.remaining -= 1
            assert self.remaining >= 0
            if op in (2, 3, 4):
                kind, yes, no = arg
                chosen = yes
                if op == 4:
                    flag = pop()
                    assert type(flag) is int
                    chosen = yes if flag else no
                height = len(stack)
                while True:
                    depth = self.run(chosen, frame, stack)
                    if depth is None:
                        assert len(stack) == height + (kind != 0x40)
                        break
                    assert len(stack) >= height
                    if depth:
                        return depth - 1
                    assert kind == 0x40
                    del stack[height:]
                    if op != 3:
                        break
            elif op == 12:
                return arg
            elif op == 13:
                flag = pop()
                assert type(flag) is int
                if flag:
                    return arg
            elif op == 16:
                n = len(self.module.signature(arg)[0])
                args = [pop() for _ in range(n)][::-1]
                stack.extend(self.call(arg, args))
            elif op == 26:
                pop()
            elif op == 27:
                flag, b, a = pop(), pop(), pop()
                assert type(flag) is int
                stack.append(a if flag else b)
            elif op == 32:
                stack.append(frame[arg])
            elif op in (33, 34):
                frame[arg] = pop() if op == 33 else stack[-1]
            elif op == 35:
                stack.append(self.globals[arg])
            elif op == 36:
                self.globals[arg] = pop()
            elif op in (65, 66):
                stack.append(arg)
            elif op in (0x28, 0x29, 0x2d, 0x2f):
                stack.append(self.load(pop() + arg, {0x28: 4, 0x29: 8, 0x2d: 1, 0x2f: 2}[op]))
            elif op in (0x36, 0x37, 0x3a):
                value = pop()
                self.put(pop() + arg, value, {0x36: 4, 0x37: 8, 0x3a: 1}[op])
            elif op == 0xfc:
                n, src, dst = pop(), pop(), pop()
                self.put(dst, self.read(src, n) if arg == 10 else (src & 255,) * n, n)
            elif op == 0x3f:
                stack.append(self.size // 65536)
            elif op in (0x45, 0x50):
                v = pop()
                assert type(v) is int
                stack.append(int(v == 0))
            elif op == 0xa7:
                stack.append(pop() & MASK)
            elif op == 0xac:
                stack.append(signed(pop(), 32) % (1 << 64))
            elif op == 0xad:
                assert type(stack[-1]) is int
            elif 0x46 <= op <= 0x5a or 0x6a <= op <= 0x88:
                b = pop()
                stack.append(arithmetic(op, pop(), b))
            else:
                raise ValueError(f'unsupported instruction {op:#x}')


def witness(module, chain, token, length, image, overlap=False):
    expect, parser, diagnose, at, record = chain
    vm = Machine(module, chain, image)
    sp, channel, edges = (vm.globals[i] for i in (0, 3, 9))
    low, high = (vm.load(edges + 4*i) for i in (channel, channel + 1))
    base = max(vm.size, (high + 65535) // 65536 * 65536)
    vm.size = base + 65536
    assert sp + 232 <= low and low + length <= high - 16 and vm.size <= module.memory[1] * 65536
    p, cursor, rows, message = (base + i for i in (13, 1024, 2048, 3072))

    def table(i, field, stride, count, extra=0):
        header, data = p + 512 + 32*i, base + 4096 + 4096*i
        tail = data + stride*count
        end = tail + extra
        vm.put(p + field, header)
        for j, value in enumerate([data, count, end, 0, 0, 0]):
            vm.put(header + 4*j, value)
        for j, value in enumerate([tail, 0, data]):
            vm.put(end + 4*j, value)
        return header, data, end

    _, text, _ = table(0, 0, 1, 8)
    mh, buf, me = table(1, 4, 1, 4, length)
    _, sources, _ = table(2, 8, 65, 1)
    _, tokens, _ = table(3, 12, 32, 1)
    dh, dest, de = table(4, 52, 64, 0, 64)
    if overlap:
        # Alias the message append with the suspended diagnose row.
        # The outermost SP check alone cannot see this corruption.
        buf = sp - 4
        vm.put(mh, buf)
        vm.put(me, buf + 4)
        vm.put(me + 8, buf)
    vm.put(text, b'abc\ndef\n', 8)
    vm.put(sources + 16, 0, 8)
    vm.put(tokens + 8, 5)
    vm.put(tokens + 12, 7)
    vm.put(tokens + 28, 0, 2)
    vm.put(p + 221, -1 if token > 1 else 0, 8)
    vm.put(cursor + 8, token, 8)
    vm.put(cursor + 16, token if token > 1 else 1, 8)
    vm.put(cursor + 24, rows + (1 << 32), 8)
    vm.put(rows + 30, 1, 1)
    for k, v in [(32, 40), (37, 0), (72, 0), (73, 0)]:
        vm.put(cursor + k, v, 1)

    # No initialization of the input message, old messages or unused
    # cursor fields. All their bytes remain independent variables.
    original = vm.mem.copy()
    view = message + (length << 32)
    pos = (0, 5, 7, 2, 2) if token == 0 else (0, 0, 0, 1, 1)
    args = (p, cursor, 44, view)
    expected = [(expect, args, sp, channel), (parser, (p, cursor, view), sp, channel),
                (diagnose, (p, token, view), sp, channel), (at, (p, *pos[:3], view), sp + 32, channel),
                (record, (p, dh, *pos[:3], low + (length << 32), 1), sp + 104, channel + 1)]
    for duplicate in (False, True):
        vm.calls.clear()
        answer = vm.call(expect, args)
        assert answer == [token], ('saved index', answer)
        assert vm.calls == expected, vm.calls
        assert vm.load(cursor + 73, 1) == 1
        assert vm.load(mh + 4) == 4 + length and vm.load(me) == buf + 4 + length
        assert vm.load(dh + 4) == 1 and vm.load(de) == dest + 64
        assert vm.read(low, length) == vm.read(buf + 4, length) == vm.read(message, length)
        assert tuple(vm.load(dest + 8*i, 8) for i in range(8)) == (*pos, 4, length, 1)
        allowed = [(sp, 232), (low, length), (high - 16, 16)]
        if not duplicate:
            allowed += [(cursor + 73, 1), (mh + 4, 4), (me, 4), (buf + 4, length),
                        (dh + 4, 4), (de, 4), (dest, 64)]
        for addr, value in vm.mem.items():
            if original.get(addr, image.get(addr, ('initial', addr))) != value:
                assert any(a <= addr < a + n for a, n in allowed), ('unexpected write', addr, value)
        original = vm.mem.copy()


def check(module, chain):
    if not __debug__:
        raise RuntimeError("symbolic execution requires Python assertions")
    image = {}
    for address, data in module.segments:
        image.update(enumerate(data, address))
    for token in (0, 1, (1 << 64) - 1):
        for length in (0, 1, 5, 17):
            witness(module, chain, token, length, image)
    print("parse_expect symbolic shared memory: 12 appends and 12 duplicate returns")

    try:
        witness(module, chain, 0, 5, image, overlap=True)
    except AssertionError as error:
        assert error.args == (("caller frame", chain[4]),), error
    else:
        raise AssertionError("accepted aliased message output")

    # The next caller can mask a bad stack pointer. Require failure at
    # the first damaged boundary, even when the final SP would agree.
    for index, suffix, at, wrong, why in (
        (chain[4], "200824000b", 1, 1, "returned globals"),
        (chain[3], "200e2403200d24000b", 1, 17, "returned globals"),
        (chain[3], "200d24000b", 1, 17, "returned globals"),
        (chain[2], "200324000b", 1, 0, "returned globals"),
        (chain[0], "200721040c000b20040b", 1, 2, "saved index"),
    ):
        body = module.bodies[index - len(module.imports)]
        pattern = bytes.fromhex(suffix)
        start = body.end - len(pattern)
        assert module.data[start:body.end] == pattern
        changed = bytearray(module.data)
        changed[start + at] = wrong
        mutant = replace(module, data=bytes(changed))
        binary.validate(mutant, index)
        try:
            witness(mutant, chain, 0, 5, image)
        except AssertionError as error:
            assert error.args[0][0] == why, error
            if why == "returned globals":
                assert error.args[0][1] == index, error
        else:
            raise AssertionError(f"accepted wrong return at {index}")
    print("parse_expect rejected 5 altered returns")
