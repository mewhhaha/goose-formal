"""Check every direct call in a Wasm module against the checked source.

Function indices come from the compiler's collection order. Two private
functions with one signature can trade places there without any sign in
the export section. Their callers still show it. Without optimization
each body must call the source functions in source order. An optimized
body may lose calls or take over those of an inlined callee, so its
calls must stay within the functions that its source can reach.

A runtime helper may call no source function and no extern. Only the
start wrapper does. It runs the global initializers and then main.

The compiler drops a branch whose condition is a literal or a module
variable that nothing assigns, even without optimization. It also follows
such a value through an immutable local and a comparison. The calls in such
a branch are left out here as well.

This walks each body with its own opcode table and does not use the
instruction reader in wasm.py. It rejects every encoding outside the
table, since a skipped byte could hide a call. Calls to runtime helpers
and to the compiler's own imports are counted but not matched. The code
of each helper must be one that helpers.py knows.
"""

from collections import Counter
from operator import eq, ge, gt, le, lt, ne

from .capture import TYPES, chain, mutable_bytes, row
from .layout import Reader, expect


MODULE, FUNCTION, VARIABLE, INTEGER, BOOL, NAME, UNARY, BINARY, CALL = 0, 3, 10, 12, 15, 17, 18, 19, 20
BODY, MEMBER, ELEMENT, IF, WHILE, ASSIGN = 11, 21, 22, 27, 28, 36
JUMPS = 33, 34, 35  # return, break and continue
MUTABLE = 1
COMPARISONS = {"==": eq, "!=": ne, "<": lt, "<=": le, ">": gt, ">=": ge}
REFERENCE = 7
EXPORT, EXTERN, DISPATCH = 4, 8, 8589934592
LINKS = ("left", "first", "right", "third")

# Imports that the compiler adds itself, see cg_host_name in codegen.goose.
RUNTIME = {name.encode() for name in """
    write print_i64 print_u64 print_f64 print_f32 print_bool format_f32 format_f64 newline abort exit
    hardware_threads thread_spawn thread_wait qput qget qpoll qlimit""".split()}
# Externs that become instructions or runtime helpers, see cg_intrinsic. An
# extern with the same name and other parameters is an ordinary import.
INLINE = {name: params.split() for name, params in {
    **dict.fromkeys(("ceilf", "fabsf", "floorf", "sqrtf", "truncf", "gs_sqrtf", "gs_f32_to_bits"), "f32"),
    **dict.fromkeys(("ceil", "fabs", "floor", "sqrt", "trunc", "gs_sqrt", "gs_f64_to_bits"), "f64"),
    **dict.fromkeys(("gs_clz", "gs_ctz", "gs_popcount", "gs_byte_swap64", "gs_f64_from_bits"), "u64"),
    **dict.fromkeys(("gs_byte_swap32", "gs_f32_from_bits"), "u32"),
    **dict.fromkeys(("gs_rotl32", "gs_rotr32"), "u32 i64"),
    **dict.fromkeys(("gs_rotl64", "gs_rotr64"), "u64 i64"),
    **dict.fromkeys(("gs_add_carry", "gs_sub_borrow"), "u64 u64 u64 u64&"),
    "gs_byte_swap16": "u16", "gs_mul_hi": "u64 u64", "gs_mul_wide": "u64 u64 u64&",
    "copysign": "f64 f64", "copysignf": "f32 f32", "gs_trim_memory": "",
    "gs_slice_pool_place": "& & i64 i64", "gs_slice_pool_free": "& & i64 i64",
    "gs_slice_pool_regrow": "& & i64 i64 i64", "gs_slice_pool_trim": "& & u8[:] i64"}.items()}

# Immediates of the instructions in the binary format of the WebAssembly
# specification, section 5.4.
NONE, INDEX, MEMORY, BYTES4, BYTES8, DIRECT, TABLE, BULK, BLOCK = range(9)
OPERANDS = [None] * 256
for op in (0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b, *range(0x45, 0xc5)):
    OPERANDS[op] = NONE
for op in (0x02, 0x03, 0x04):
    OPERANDS[op] = BLOCK
for op in (0x0c, 0x0d, *range(0x20, 0x25), 0x3f, 0x40, 0x41, 0x42):
    OPERANDS[op] = INDEX
for op in range(0x28, 0x3f):
    OPERANDS[op] = MEMORY
OPERANDS[0x43], OPERANDS[0x44], OPERANDS[0x10], OPERANDS[0x0e], OPERANDS[0xfc] = (
    BYTES4, BYTES8, DIRECT, TABLE, BULK)
VALUES = {0x7f, 0x7e, 0x7d, 0x7c}
# memory.copy and memory.fill name one or two memories. The first eight
# are the saturating conversions.
BULK_OPERANDS = {**dict.fromkeys(range(8), 0), 10: 2, 11: 1}


def direct_calls(code, start, end, starts=None):
    """List the targets of all call instructions between two offsets.

    Also append the offset of every instruction to starts, if given.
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
        if starts is not None:
            starts.append(i)
        op = code[i]
        operands = OPERANDS[op]
        i += 1
        if operands == INDEX:
            skip()
        elif operands == MEMORY:
            # A larger first operand names another memory in a third one.
            expect(code[i] < 0x40, "memory operand is outside the call check")
            i += 1
            skip()
        elif operands == BLOCK:
            # Either one byte or the index of a function type. The other
            # one-byte forms introduce references with a longer operand.
            single = code[i]
            skip()
            expect(single in VALUES or single == 0x40 or code[i - 1] < 0x40, "block type is outside the call check")
        elif operands == DIRECT:
            calls.append(u32())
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
            expect(body.byte() in VALUES, "local type is outside the call check")
        index = binary.imported + rank
        result[index] = direct_calls(binary.code, offset + body.i, offset + length)
        expect(all(i < binary.imported + len(binary.bodies) for i in result[index]), "call of a missing function")
    return result


def import_indices(binary):
    """Find the import of each extern function."""
    found = {}
    for i, (module, field, _) in enumerate(binary.function_imports):
        if module == b"goose":
            expect(field in RUNTIME, "unknown runtime import")
        else:
            expect(module == b"env", "import from an unknown module")
            found.setdefault(field, []).append(i)
    return found


def fixed_flags(ir):
    """Find the module-wide booleans and integers that keep the literal they start with.

    Also list every variable that may change. A `let` can be one of them,
    since the language lets a mutable reference point to it.
    """
    nodes, types = ir["nodes"], ir["types"]
    flags, changed = {}, set()
    for module in (n for n in nodes if n["kind"] == MODULE):
        for decl in chain(nodes, module["first"]):
            if decl["kind"] == VARIABLE and decl["right"] >= 0:
                value = row(nodes, decl["right"])
                if value["kind"] in (BOOL, INTEGER) and value["type_id"] == decl["type_id"] in (1, 5):
                    flags[decl["symbol"]] = value["integer"]
    # An assignment or a mutable reference, as an argument or in a
    # binding, may change a variable.
    for node in nodes:
        target = -1
        if node["kind"] == ASSIGN:
            target = node["left"]
        elif node["kind"] == UNARY and node["type_id"] >= 0:
            kind = row(types, node["type_id"])
            if kind["kind"] == REFERENCE:
                target = node["left"]
        while target >= 0 and nodes[target]["kind"] in (MEMBER, ELEMENT, UNARY):
            target = nodes[target]["left"]
        if target >= 0 and nodes[target]["kind"] == NAME:
            changed.add(nodes[target]["symbol"])
    return {symbol: value for symbol, value in flags.items() if symbol not in changed}, changed


def source_calls(ir, indices, imports, optimization=0, uses=None):
    """List the calls of each function in the order of their evaluation.

    Also add the symbols that each function names to uses, if given.
    """
    nodes, symbols, tokens = ir["nodes"], ir["symbols"], ir["tokens"]

    def spelled(param):
        kind = row(ir["types"], param["type_id"])
        if kind["kind"] == 7:  # A reference. Only scalars need their name.
            return TYPES.get(kind["element"], ("",))[0] + "&"
        return "u8[:]" if mutable_bytes(kind) else TYPES.get(param["type_id"], ("",))[0]

    def inlined(name, callee):
        return name in INLINE and [spelled(p) for p in chain(nodes, callee["first"])] == INLINE[name]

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
        name = name.strip('"')
        found = imports.get(name.encode(), [None] if inlined(name, callee) else [])
        expect(len(found) == 1, f"expected one import of the extern function {name}")
        return found[0]

    flags, changed = fixed_flags(ir)

    def known(i):
        """The value of a condition that the compiler decides, or None."""
        node = row(nodes, i)
        if node["coerced_type"] != -1:
            return None
        if node["kind"] == BOOL or node["kind"] == INTEGER and node["type_id"] == 5:
            return node["integer"]
        if node["kind"] == NAME:
            if node["symbol"] in changed:
                return None
            decl = symbols[node["symbol"]]["node"] if 0 <= node["symbol"] < len(symbols) else -1
            if decl >= 0 and nodes[decl]["kind"] == VARIABLE and not nodes[decl]["flags"] & MUTABLE and node["symbol"] not in flags:
                # A local that never changes. Its value comes before its use.
                value = nodes[decl]["right"]
                return known(value) if value >= 0 and nodes[value]["type_id"] == nodes[decl]["type_id"] else None
            return flags.get(node["symbol"])
        text = row(tokens, node["token"])["text"]
        if node["kind"] == UNARY and text == "!":
            value = known(node["left"])
            return None if value is None else int(not value)
        if node["kind"] == BINARY and text in COMPARISONS:
            sides = known(node["left"]), known(node["right"])
            return None if None in sides else int(COMPARISONS[text](*sides))
        if node["kind"] == BINARY and text in ("&&", "||"):
            left = known(node["left"])
            # The right side only counts if the left side doesn't decide.
            return left if left is None or left == (text == "||") else known(node["right"])
        return None

    def skipped(node):
        """The part of an expression or statement that has no code."""
        if node["kind"] in (IF, WHILE):
            value = known(node["left"])
            return None if value is None else "third" if value else "right"
        if node["kind"] == BINARY and (text := row(tokens, node["token"])["text"]) in ("&&", "||"):
            return "right" if known(node["left"]) == (text == "||") else None
        return None

    def leaves(node):
        """Whether the statements behind this one never run, because it always takes an arm that jumps away."""
        if node["kind"] != IF or (value := known(node["left"])) is None:
            return False
        arm = node["right" if value else "third"]
        if arm < 0 or nodes[arm]["kind"] != BODY:
            return False
        return any(n["kind"] in JUMPS for n in chain(nodes, nodes[arm]["first"]))

    def collect(first, found=None):
        calls = []
        seen = set()
        # A call comes after its arguments. Visit it a second time then.
        stack = [(i, False) for i in first]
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
            if optimization != 0 or not leaves(node):
                stack.append((node["next"], False))
            if i in indices:  # A nested function has its own body.
                continue
            if node["kind"] == CALL:
                stack.append((i, True))
            elif node["kind"] == NAME and found is not None and node["symbol"] not in flags:
                found.add(node["symbol"])
            dead = skipped(node) if optimization == 0 else None
            stack.extend((node[key], False) for key in reversed(LINKS) if key != dead)
            stack.append((node["captures"], False))
        return [i for i in calls if i is not None]

    named = (lambda index: None) if uses is None else (lambda index: uses.setdefault(index, set()))
    result = {index: collect([nodes[root][key] for key in reversed(LINKS)] + [nodes[root]["captures"]], named(index))
              for root, index in indices.items()}
    start = []
    main = []
    for module in (n for n in nodes if n["kind"] == MODULE):
        for decl in chain(nodes, module["first"]):
            if decl["kind"] == VARIABLE:
                start += collect([decl["right"]])
            elif decl["id"] in indices and row(tokens, decl["token"])["text"] == "main" and module["id"] == 0:
                main.append(indices[decl["id"]])
    expect(len(main) <= 1, "ambiguous main function")
    return result, start, main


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
    expect(not binary.has_start, "a start section is outside the call check")
    imports = import_indices(binary)
    explained = {*indices.values(), *(i for found in imports.values() for i in found)}
    uses = {}
    expected, initial, main = source_calls(ir, indices, imports, optimization, uses)
    actual = module_calls(binary)
    limit = None if optimization == 0 else reachable(expected)
    names = {index: root for root, index in indices.items()}

    def label(index):
        if index not in names:
            return binary.function_imports[index][1].decode()
        token = row(ir["tokens"], ir["nodes"][names[index]]["token"])
        return f"{token['text']} at line {token['line']}"

    def compare(name, calls, wanted):
        at = next((n for n, pair in enumerate(zip(calls, wanted)) if pair[0] != pair[1]),
                  min(len(calls), len(wanted)))
        found, source = (label(c[at]) if at < len(c) else "nothing" for c in (calls, wanted))
        expect(calls == wanted, f"call {at + 1} in {name} reaches {found}, in source order it is {source}")

    def bounded(name, calls, allowed):
        extra = set(calls) - allowed
        expect(not extra, f"{name} calls {', '.join(map(label, sorted(extra)))}, which its source cannot reach")

    wrappers = [i for i, exported in binary.exports.items() if "_start" in exported]
    expect(len(wrappers) == 1 and wrappers[0] in actual and wrappers[0] not in names, "expected one start wrapper")
    for index in actual:
        exported = set(binary.exports.get(index, ()))
        if index in names:
            decl = ir["nodes"][names[index]]
            own = {row(ir["tokens"], decl["token"])["text"]} if decl["flags"] & EXPORT else set()
            expect(exported == own, f"{label(index)} is exported as {sorted(exported) or 'nothing'}")
        else:
            allowed = {"_start"} if index == wrappers[0] else {"goose.reserve", "goose.worker"}
            expect(exported <= allowed, f"unknown export of runtime helper {index}")
    total = runtime = 0
    for index, body in actual.items():
        calls = [i for i in body if i in explained]
        expect(wrappers[0] not in body, "call of the start wrapper")
        if index in names:
            total += len(calls)
            runtime += len(body) - len(calls)
            if limit is None:
                compare(label(index), calls, expected[index])
            else:
                bounded(label(index), calls, limit[index])
        elif index != wrappers[0]:
            expect(not calls, f"runtime helper {index} calls {', '.join(map(label, calls))}")
        else:
            # Imported modules initialize their globals first. Their order
            # in the wrapper is not checked, only that main comes last.
            if main:
                expect(calls[-1:] == main, "the start wrapper does not end with main")
                calls = calls[:-1]
            if limit is None:
                expect(Counter(calls) == Counter(initial), "the start wrapper differs from the global initializers")
            else:
                bounded("the start wrapper", calls, set(initial).union(*(limit.get(i, ()) for i in initial)))
    # helpers.py reads instructions with direct_calls above.
    from . import helpers, places
    known = helpers.check(binary, [i for i in actual if i not in names and i != wrappers[0]])
    places.check(ir, binary, indices, uses, limit, wrappers[0])
    return {"functions": len(indices), "calls": total, "runtime_calls": runtime, "helpers": sorted(known.values())}
