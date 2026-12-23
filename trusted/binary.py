"""Read and type check a Wasm module without the section reader in layout.py.

layout.py finds the bytes that a proof talks about. A wrong boundary, type
or export there would attach the proof to other code. This file reads the
whole module again, following the binary format of the WebAssembly
specification from top to bottom, and `compare` requires both results to
agree. `validate` types a function body with the algorithm in the appendix
of the specification, so saved proofs do not depend on Node for that.

Only the features that the pinned compiler emits are known. Anything else
is refused, including integers with more bytes than they need outside
function bodies.
"""

from dataclasses import dataclass, field


I32, I64, F32, F64 = 0x7f, 0x7e, 0x7d, 0x7c
NUMBERS = (I32, I64, F32, F64)
FUNCTION, TABLE, MEMORY, GLOBAL = range(4)
PAGES = 65536


def require(ok, why):
    if not ok:
        raise ValueError(f"Wasm module: {why}")


class Bytes:
    def __init__(self, data, start, end):
        self.data, self.at, self.end = data, start, end

    def byte(self):
        require(self.at < self.end, "unexpected end")
        self.at += 1
        return self.data[self.at - 1]

    def expect(self, *values):
        found = self.byte()
        require(found in values, f"unexpected byte {found:02x} at offset {self.at - 1}")
        return found

    def leb(self, bits, signed=False, minimal=False):
        """Integers of the format, including its limits on unused bits."""
        value = shift = 0
        while True:
            x = self.byte()
            value |= (x & 127) << shift
            shift += 7
            if x < 128:
                break
            require(shift < bits, "integer too long")
        if signed and x & 64:
            value -= 1 << shift
        low, high = (-(1 << bits - 1), 1 << bits - 1) if signed else (0, 1 << bits)
        require(low <= value < high, "integer out of range")
        require(not minimal or shift == 7 or x, "padded integer")
        return value

    def size(self):
        return self.leb(32, minimal=True)

    def part(self):
        length = self.size()
        require(length <= self.end - self.at, "content runs past its container")
        self.at += length
        return Bytes(self.data, self.at - length, self.at)

    def items(self, read):
        return [read() for _ in range(self.size())]

    def done(self):
        require(self.at == self.end, f"unread bytes at offset {self.at}")


@dataclass
class Body:
    locals: list
    groups: list
    start: int  # of the local declarations
    code: int
    end: int


@dataclass
class Module:
    data: bytes
    types: list = field(default_factory=list)
    imports: list = field(default_factory=list)
    functions: list = field(default_factory=list)  # type indices, imports first
    tables: int = 0
    memory: tuple | None = None
    globals: list = field(default_factory=list)
    exports: dict = field(default_factory=dict)
    bodies: list = field(default_factory=list)
    segments: list = field(default_factory=list)
    contents: dict = field(default_factory=dict)  # of whole sections

    def signature(self, index):
        require(0 <= index < len(self.functions), "unknown function")
        return self.types[self.functions[index]]


def constant(r):
    """A constant initializer. The compiler writes numbers only."""
    op = r.expect(0x41, 0x42, 0x43, 0x44)
    if op in (0x41, 0x42):
        value = r.leb(32 if op == 0x41 else 64, signed=True)
    else:
        value = bytes(r.byte() for _ in range(4 if op == 0x43 else 8))
    r.expect(0x0b)
    return {0x41: I32, 0x42: I64, 0x43: F32, 0x44: F64}[op], value


def read(data):
    m = Module(data)
    require(data[:8] == b"\0asm\1\0\0\0", "wrong magic number or version")
    r = Bytes(data, 8, len(data))
    declared = []
    last = 0

    def limits(s):
        bounded = s.expect(0, 1)
        low = s.size()
        high = s.size() if bounded else None
        require(high is None or low <= high, "limits out of order")
        return low, high

    def function_type():
        s.expect(0x60)
        return tuple(bytes(s.items(lambda: s.expect(*NUMBERS))) for _ in range(2))

    def function_import():
        names = [bytes(s.items(s.byte)) for _ in range(2)]
        for name in names:
            name.decode()
        s.expect(FUNCTION)
        ty = s.size()
        require(ty < len(m.types), "unknown import type")
        m.functions.append(ty)
        return (*names, m.types[ty])

    def table():
        s.expect(0x70)
        limits(s)

    def variable():
        ty, mutable = s.expect(*NUMBERS), s.expect(0, 1)
        found, value = constant(s)
        require(found == ty, "wrong type of a global initializer")
        return ty, mutable, value

    def export():
        name = bytes(s.items(s.byte)).decode()
        kind, index = s.expect(FUNCTION, TABLE, MEMORY, GLOBAL), s.size()
        count = (len(m.functions), m.tables, int(m.memory is not None), len(m.globals))[kind]
        require(index < count, "export of an unknown item")
        require(name not in m.exports, "duplicate export")
        m.exports[name] = kind, index

    def body():
        b = s.part()
        start = b.at
        groups = [(b.size(), b.expect(*NUMBERS)) for _ in range(b.size())]
        params = m.types[declared[len(m.bodies)]][0]
        require(len(params) + sum(n for n, _ in groups) < 50000, "too many locals")
        types = [*params, *(ty for n, ty in groups for _ in range(n))]
        require(b.at < b.end and data[b.end - 1] == 0x0b, "function body without an end")
        m.bodies.append(Body(types, groups, start, b.at, b.end))

    def segment():
        s.expect(0)
        ty, base = constant(s)
        require(ty == I32 and m.memory is not None, "invalid data segment")
        content = s.part()
        m.segments.append((base, data[content.at:content.end]))

    while r.at < r.end:
        kind = r.expect(*range(1, 8), 10, 11)
        require(kind > last, "sections out of order")
        last = kind
        s = r.part()
        m.contents[kind] = s.at, s.end
        if kind == 1:
            m.types = s.items(function_type)
        elif kind == 2:
            m.imports = s.items(function_import)
        elif kind == 3:
            declared = s.items(s.size)
            require(all(ty < len(m.types) for ty in declared), "unknown function type")
            m.functions += declared
        elif kind == 4:
            m.tables = len(s.items(table))
        elif kind == 5:
            found = s.items(lambda: limits(s))
            require(len(found) == 1, "expected one memory")
            m.memory, = found
            require(max(n for n in m.memory if n is not None) <= PAGES, "memory above 4 GiB")
        elif kind == 6:
            m.globals = s.items(variable)
        elif kind == 7:
            s.items(export)
        elif kind == 10:
            count = s.size()
            require(count == len(declared), "function and code sections differ")
            for _ in range(count):
                body()
        else:
            s.items(segment)
        s.done()
    require(len(m.bodies) == len(declared), "missing code section")
    return m


def compare(module, layout):
    """Require the reader used by the proofs to have found the same module."""
    def same(name, first, second):
        require(first == second, f"readers disagree on {name}")

    same("the imports", module.imports, list(layout.function_imports))
    same("the import count", len(module.imports), layout.imported)
    same("the signatures", [module.types[i] for i in module.functions[len(module.imports):]], layout.signatures)
    names = {}
    for name, (kind, index) in module.exports.items():
        if kind == FUNCTION:
            names.setdefault(index, []).append(name)
    same("the exports", names, layout.exports)
    same("the start section", False, layout.has_start)
    start, end = module.contents.get(6, (0, 0))
    same("the globals", module.data[start:end], layout.globals)
    if module.memory and module.memory[1] is not None:
        same("the memory limits", module.memory, tuple(layout.page_limits().values()))
    same("the data segments", module.segments, list(layout.active_segments()) if layout.data else [])
    # A body is identified by its offset in the file and by its bytes.
    same("the function count", len(module.bodies), len(layout.bodies))
    for body, (base, offset, length) in zip(module.bodies, layout.bodies):
        same("a function boundary", (body.start, body.end), (base, base + length))
        same("the bytes of a function", module.data[body.start:body.end], layout.code[offset:offset + length])


# Result and operand types of the plain instructions, by opcode range.
PLAIN = {}


def plain(first, last, operands, *results):
    for op in range(first, last + 1):
        PLAIN[op] = operands, results


plain(0x45, 0x45, [I32], I32)
plain(0x46, 0x4f, [I32] * 2, I32)
plain(0x50, 0x50, [I64], I32)
plain(0x51, 0x5a, [I64] * 2, I32)
plain(0x5b, 0x60, [F32] * 2, I32)
plain(0x61, 0x66, [F64] * 2, I32)
plain(0x67, 0x69, [I32], I32)
plain(0x6a, 0x78, [I32] * 2, I32)
plain(0x79, 0x7b, [I64], I64)
plain(0x7c, 0x8a, [I64] * 2, I64)
plain(0x8b, 0x91, [F32], F32)
plain(0x92, 0x98, [F32] * 2, F32)
plain(0x99, 0x9f, [F64], F64)
plain(0xa0, 0xa6, [F64] * 2, F64)
for op, (source, result) in enumerate((
        (I64, I32), (F32, I32), (F32, I32), (F64, I32), (F64, I32), (I32, I64), (I32, I64), (F32, I64), (F32, I64),
        (F64, I64), (F64, I64), (I32, F32), (I32, F32), (I64, F32), (I64, F32), (F64, F32), (I32, F64), (I32, F64),
        (I64, F64), (I64, F64), (F32, F64), (F32, I32), (F64, I64), (I32, F32), (I64, F64)), 0xa7):
    plain(op, op, [source], result)
plain(0xc0, 0xc1, [I32], I32)
plain(0xc2, 0xc4, [I64], I64)
SATURATED = [(F32, I32), (F32, I32), (F64, I32), (F64, I32), (F32, I64), (F32, I64), (F64, I64), (F64, I64)]
# Type and largest alignment exponent of the loads and stores.
ACCESS = {0x28 + n: item for n, item in enumerate((
    (I32, 2), (I64, 3), (F32, 2), (F64, 3), (I32, 0), (I32, 0), (I32, 1), (I32, 1), (I64, 0), (I64, 0), (I64, 1),
    (I64, 1), (I64, 2), (I64, 2), (I32, 2), (I64, 3), (F32, 2), (F64, 3), (I32, 0), (I32, 1), (I64, 0), (I64, 1),
    (I64, 2)))}


@dataclass
class Frame:
    op: int
    params: bytes
    results: bytes
    height: int
    unreachable: bool = False


def validate(m, index):
    """Type one body. None stands for a value of unknown type in dead code."""
    rank = index - len(m.imports)
    require(0 <= rank < len(m.bodies), "unknown function body")
    body = m.bodies[rank]
    r = Bytes(m.data, body.code, body.end)
    results = m.signature(index)[1]
    stack = []
    frames = [Frame(0x02, b"", results, 0)]

    def pop(expected=None):
        frame = frames[-1]
        if len(stack) == frame.height:
            require(frame.unreachable, "missing operand")
            return expected
        found = stack.pop()
        require(found is None or expected is None or found == expected, "wrong operand type")
        return expected if found is None else found

    def take(types):
        for ty in reversed(types):
            pop(ty)

    def dead():
        del stack[frames[-1].height:]
        frames[-1].unreachable = True

    def label():
        depth = r.leb(32)
        require(depth < len(frames), "unknown label")
        frame = frames[-1 - depth]
        return frame.params if frame.op == 0x03 else frame.results

    def block():
        first = r.data[r.at] if r.at < r.end else 0
        if first == 0x40:
            r.byte()
            return b"", b""
        if first in NUMBERS:
            return b"", bytes([r.byte()])
        ty = r.leb(33, signed=True)
        require(0 <= ty < len(m.types), "unknown block type")
        return m.types[ty]

    def close():
        frame = frames[-1]
        take(frame.results)
        require(len(stack) == frame.height, "values left in a block")
        return frames.pop()

    def memory():
        require(m.memory is not None, "missing memory")

    while frames:
        op = r.byte()
        if op in PLAIN:
            operands, produced = PLAIN[op]
            take(operands)
            stack.extend(produced)
        elif 0x20 <= op <= 0x22:
            i = r.leb(32)
            require(i < len(body.locals), "unknown local")
            if op != 0x20:
                pop(body.locals[i])
            if op != 0x21:
                stack.append(body.locals[i])
        elif op in (0x23, 0x24):
            i = r.leb(32)
            require(i < len(m.globals), "unknown global")
            ty, mutable, _ = m.globals[i]
            if op == 0x23:
                stack.append(ty)
            else:
                require(mutable, "write to a constant global")
                pop(ty)
        elif op in ACCESS:
            memory()
            ty, alignment = ACCESS[op]
            # Bit 6 would announce a memory index.
            require(r.leb(32) <= alignment, "alignment larger than the access")
            r.leb(32)
            if op >= 0x36:
                pop(ty)
            pop(I32)
            if op < 0x36:
                stack.append(ty)
        elif op == 0x41:
            r.leb(32, signed=True)
            stack.append(I32)
        elif op == 0x42:
            r.leb(64, signed=True)
            stack.append(I64)
        elif op in (0x43, 0x44):
            for _ in range(4 if op == 0x43 else 8):
                r.byte()
            stack.append(F32 if op == 0x43 else F64)
        elif op in (0x02, 0x03, 0x04):
            params, produced = block()
            if op == 0x04:
                pop(I32)
            take(params)
            frames.append(Frame(op, params, produced, len(stack)))
            stack.extend(params)
        elif op == 0x05:
            frame = close()
            require(frame.op == 0x04, "else without if")
            frames.append(Frame(op, frame.params, frame.results, len(stack)))
            stack.extend(frame.params)
        elif op == 0x0b:
            frame = close()
            require(frame.op != 0x04 or frame.params == frame.results, "missing else")
            stack.extend(frame.results)
        elif op == 0x0c:
            take(label())
            dead()
        elif op == 0x0d:
            types = label()
            pop(I32)
            take(types)
            stack.extend(types)
        elif op == 0x0e:
            count = r.leb(32)
            require(count <= r.end - r.at, "branch table too long")
            targets = [label() for _ in range(count + 1)]
            pop(I32)
            for types in targets:
                require(len(types) == len(targets[-1]), "labels of different arity")
                # Check without consuming. Unknown values stay unknown.
                saved = stack[:]
                take(types)
                stack[:] = saved
            dead()
        elif op == 0x0f:
            take(results)
            dead()
        elif op == 0x00:
            dead()
        elif op == 0x10:
            params, produced = m.signature(r.leb(32))
            take(params)
            stack.extend(produced)
        elif op == 0x1a:
            pop()
        elif op == 0x1b:
            pop(I32)
            first = pop()
            second = pop(first)
            stack.append(second)
        elif op in (0x3f, 0x40):
            memory()
            r.expect(0)
            if op == 0x40:
                pop(I32)
            stack.append(I32)
        elif op == 0xfc:
            kind = r.leb(32)
            if kind < 8:
                pop(SATURATED[kind][0])
                stack.append(SATURATED[kind][1])
            else:
                require(kind in (10, 11), f"unknown instruction fc {kind}")
                memory()
                for _ in range(2 if kind == 10 else 1):
                    r.expect(0)
                take([I32] * 3)
        else:
            require(op == 0x01, f"unknown instruction {op:02x}")
    r.done()
