"""Check the addresses of the module variables against every compiled body.

The proofs take the address of a mutable module variable from the order of the
declarations, see Projection.data_places. If this rule were wrong, a proof
could speak about one variable while the code uses another one.

Without optimization a body must contain an address of each variable that its
source names, and of no other one. An optimized body may take over those of an
inlined callee, so its addresses must belong to variables that its source can
reach. A runtime helper may not contain any. Only the start wrapper does, which
stores the initial values.

A number that is no address can lie in the same range. The compiler passes the
line of a statement to the code that ends the program, so the lines of the
functions in question are left out, and so are the integers in their source.
"""

from bisect import bisect_right

from . import linkage
from .capture import Projection
from .layout import Reader, expect
from .variables import is_variable


def areas(ir):
    """The first address, the end and the symbol of each module variable."""
    project = Projection({key: ir.get(key) for key in ("nodes", "tokens", "types", "symbols", "pointer_bytes")})
    return [(at, at + size, i) for i, _, size, at in project.data_places() if is_variable(ir, i)]


def constants(binary):
    """The i32 constants of each body."""
    code = binary.code

    def value(i):
        x = shift = 0
        while True:
            byte = code[i]
            x |= (byte & 127) << shift
            shift += 7
            i += 1
            if byte < 128:
                return x - (1 << shift) if byte & 64 else x

    result = {}
    for rank, (_, offset, length) in enumerate(binary.bodies):
        body = Reader(code[offset:offset + length])
        for _ in range(body.u32()):
            body.u32()
            body.byte()
        starts = []
        linkage.direct_calls(code, offset + body.i, offset + length, starts)
        result[binary.imported + rank] = {value(i + 1) for i in starts if code[i] == 0x41}
    return result


def plain_numbers(ir, root):
    """The lines and the integers of one function."""
    nodes, tokens = ir["nodes"], ir["tokens"]
    lines, numbers, todo, seen = [], set(), [root], set()
    while todo:
        i = todo.pop()
        if i < 0 or i in seen:
            continue
        seen.add(i)
        node = nodes[i]
        if node["token"] >= 0:
            lines.append(tokens[node["token"]]["line"])
        if node["kind"] == linkage.INTEGER:
            numbers.add(node["integer"])
        todo += [node[key] for key in linkage.LINKS]
        if i != root:
            todo.append(node["next"])
    return {*range(min(lines), max(lines) + 1), *numbers}


def check(ir, binary, indices, uses, reach, start):
    """Compare all bodies. Without optimization there is no reach."""
    listed = areas(ir)
    if not listed:
        return
    firsts = [first for first, _, _ in listed]
    names = {index: root for root, index in indices.items()}

    def label(symbol):
        return ir["tokens"][ir["symbols"][symbol]["name_token"]]["text"]

    def variable(number):
        i = bisect_right(firsts, number) - 1
        return listed[i][2] if i >= 0 and number < listed[i][1] else None

    known = {symbol for _, _, symbol in listed}
    for index, numbers in constants(binary).items():
        found = {n: symbol for n in numbers if (symbol := variable(n)) is not None}
        if index not in names:
            expect(index == start or not found, f"runtime helper {index} contains the address of a module variable")
            continue
        text = label(ir["nodes"][names[index]]["symbol"])
        near = {index} if reach is None else {index, *(i for i in reach[index] if i in names)}
        allowed = known & set().union(*(uses[i] for i in near))
        extra = {n: symbol for n, symbol in found.items() if symbol not in allowed}
        if extra:
            plain = set().union(*(plain_numbers(ir, names[i]) for i in near))
            extra = {label(symbol) for n, symbol in extra.items() if n not in plain}
            expect(not extra, f"{text} contains the address of {', '.join(sorted(extra))}, which its source cannot reach")
        if reach is None:
            missing = {label(symbol) for symbol in allowed - set(found.values())}
            expect(not missing, f"{text} lacks the address of {', '.join(sorted(missing))}")
