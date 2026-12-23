"""Check every direct call in a Wasm module against the checked source.

Function indices come from the compiler's collection order. Two private
functions with one signature can trade places there without any sign in
the export section. Their callers still show it. Without optimization
each body must call the source functions in source order. An optimized
body may lose calls or take over those of an inlined callee, so its
calls must stay within the functions that its source can reach.

This walks each body with its own opcode table and does not use the
instruction reader in wasm.py. Calls to runtime helpers and to the
compiler's own imports are counted but not explained.
"""

from .capture import chain, row
from .layout import Reader, expect


FUNCTION, CALL = 3, 20
EXTERN, DISPATCH = 8, 8589934592
LINKS = ("left", "first", "right", "third")
PARTS = (*LINKS, "next", "captures")

# Immediates of the instructions in the binary format of the WebAssembly
# specification, section 5.4. Block types share the LEB of an index.
NONE, INDEX, MEMORY, BYTES4, BYTES8, DIRECT, TABLE, BULK = range(8)
OPERANDS = [None] * 256
for op in (0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b, *range(0x45, 0xc5)):
    OPERANDS[op] = NONE
for op in (0x02, 0x03, 0x04, 0x0c, 0x0d, *range(0x20, 0x25), 0x3f, 0x40, 0x41, 0x42):
    OPERANDS[op] = INDEX
for op in range(0x28, 0x3f):
    OPERANDS[op] = MEMORY
OPERANDS[0x43], OPERANDS[0x44], OPERANDS[0x10], OPERANDS[0x0e], OPERANDS[0xfc] = (
    BYTES4, BYTES8, DIRECT, TABLE, BULK)
# memory.copy and memory.fill name one or two memories. The first eight
# are the saturating conversions.
BULK_OPERANDS = {**dict.fromkeys(range(8), 0), 10: 2, 11: 1}


def direct_calls(code, start, end, sites=False):
    """List the targets of all call instructions between two offsets.

    With sites, list each target with the offsets of its operand.
    """
    calls = []
    i = start

    def skip():
        nonlocal i
        while code[i] > 127:
            i += 1
        i += 1

    def u32():
        nonlocal i
        first = i
        skip()
        expect(i - first <= 5, "unterminated u32")
        return sum((x & 127) << 7 * n for n, x in enumerate(code[first:i]))

    while i < end:
        op = code[i]
        operands = OPERANDS[op]
        i += 1
        if operands == INDEX:
            skip()
        elif operands == MEMORY:
            skip()
            skip()
        elif operands == DIRECT:
            at = i
            target = u32()
            calls.append((at, i, target) if sites else target)
        elif operands == BYTES4:
            i += 4
        elif operands == BYTES8:
            i += 8
        elif operands == TABLE:
            for _ in range(u32() + 1):
                skip()
        elif operands == BULK:
            kind = u32()
            expect(kind in BULK_OPERANDS, f"instruction fc {kind} is outside the call check")
            for _ in range(BULK_OPERANDS[kind]):
                skip()
        else:
            # Among others call_indirect, whose target no body shows.
            expect(operands == NONE, f"instruction {op:02x} is outside the call check")
    expect(i == end and code[end - 1] == 0x0b, "instructions run past their function body")
    return calls


def module_calls(binary):
    result = {}
    for rank, (_, offset, length) in enumerate(binary.bodies):
        body = Reader(binary.code[offset:offset + length])
        for _ in range(body.u32()):
            body.u32()
            body.byte()
        index = binary.imported + rank
        result[index] = direct_calls(binary.code, offset + body.i, offset + length)
        expect(all(i < binary.imported + len(binary.bodies) for i in result[index]), "call of a missing function")
    return result


def import_indices(binary):
    """Find the import of each extern function. The module goose is the runtime's."""
    found = {}
    for i, (module, field, _) in enumerate(binary.function_imports):
        if module != b"goose":
            found.setdefault(field, []).append(i)
    return found


def source_calls(ir, indices, imports):
    """List the calls of each function in the order of their evaluation."""
    nodes, symbols, tokens = ir["nodes"], ir["symbols"], ir["tokens"]

    def targets(node):
        # A call that selects a function by its enum argument lists one
        # binding for each variant. The code tests the variants in order.
        return map(target, chain(nodes, node["third"])) if node["flags"] & DISPATCH else [target(node)]

    def target(node):
        if node["symbol"] < 0:  # A builtin such as len or push.
            return None
        root = row(symbols, node["symbol"])["node"]
        if root in indices:
            return indices[root]
        if root < 0:
            return None
        callee = row(nodes, root)
        expect(callee["kind"] == FUNCTION and callee["flags"] & EXTERN, "call of a function without a body")
        # `extern fn f() = "name"` keeps the token of the name.
        name = row(tokens, callee["integer"] if callee["integer"] >= 0 else callee["token"])["text"]
        # An extern without its own import is an instruction or a helper.
        found = imports.get(name.strip('"').encode(), [None])
        expect(len(found) == 1, "ambiguous import of an extern function")
        return found[0]

    result = {}
    for root, index in indices.items():
        calls = []
        seen = set()
        # A call comes after its arguments. Visit it a second time then.
        decl = nodes[root]
        stack = [(decl[key], False) for key in reversed(LINKS)] + [(decl["captures"], False)]
        while stack:
            i, evaluated = stack.pop()
            if i < 0:
                continue
            node = nodes[i]
            if evaluated:
                calls.extend(targets(node))
                continue
            if i in seen:
                continue
            seen.add(i)
            stack.append((node["next"], False))
            if i in indices:  # A nested function has its own body.
                continue
            if node["kind"] == CALL:
                stack.append((i, True))
            stack.extend((node[key], False) for key in reversed(LINKS))
            stack.append((node["captures"], False))
        result[index] = [i for i in calls if i is not None]
    return result


def reachable(calls):
    """Close the call graph. Members of a cycle share one set."""
    result = {}
    order, low, path, work = {}, {}, [], []
    for start in calls:
        if start in order:
            continue
        work.append((start, iter(calls[start])))
        order[start] = low[start] = len(order)
        path.append(start)
        while work:
            i, rest = work[-1]
            for j in rest:
                if j not in calls:  # An import.
                    continue
                if j not in order:
                    order[j] = low[j] = len(order)
                    path.append(j)
                    work.append((j, iter(calls[j])))
                    break
                if j not in result:
                    low[i] = min(low[i], order[j])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[i])
                if low[i] == order[i]:
                    members = path[path.index(i):]
                    del path[-len(members):]
                    found = {j for m in members for j in calls[m]}
                    for j in list(found):
                        found |= result.get(j, set())
                    result.update(dict.fromkeys(members, found))
    return result


def check(ir, binary, indices, optimization):
    """Compare all bodies, whether or not a proof covers them."""
    imports = import_indices(binary)
    explained = {*indices.values(), *(i for found in imports.values() for i in found)}
    expected = source_calls(ir, indices, imports)
    actual = module_calls(binary)
    limit = None if optimization == 0 else reachable(expected)
    names = {index: root for root, index in indices.items()}

    def label(index):
        if index not in names:
            return binary.function_imports[index][1].decode()
        token = row(ir["tokens"], ir["nodes"][names[index]]["token"])
        return f"{token['text']} at line {token['line']}"

    total = runtime = 0
    for index in indices.values():
        calls = [i for i in actual[index] if i in explained]
        total += len(calls)
        runtime += len(actual[index]) - len(calls)
        if limit is None:
            if calls != expected[index]:
                at = next((n for n, pair in enumerate(zip(calls, expected[index])) if pair[0] != pair[1]),
                          min(len(calls), len(expected[index])))
                found, wanted = (label(c[at]) if at < len(c) else "nothing" for c in (calls, expected[index]))
                raise ValueError(f"Wasm capture: call {at + 1} in {label(index)} reaches {found}, "
                                 f"in source order it is {wanted}")
        else:
            extra = set(calls) - limit[index]
            expect(not extra, f"{label(index)} calls {', '.join(map(label, sorted(extra)))}, "
                              "which its source cannot reach")
    return {"functions": len(indices), "calls": total, "runtime_calls": runtime}
