"""Test direct lookups, callbacks and walks over nodes, slots and specializations."""
import json
import sys
from pathlib import Path

from changes import changed_steps, checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome
from trusted import capture, syntax


MASK = (1 << 64) - 1
I32 = (1 << 32) - 1
EXTRA = 1 << 47
PARAM, READ, BLOCK, CALL, FUNCTION_VALUE = 4, 10, 11, 20, 43


def node(kind, flags=0, symbol=I32):
    return (0, flags, kind, *([0] * 8), symbol)


def symbol(value, flags):
    return (0, 0, value, 0, 0, flags)


def cases(callback):
    source, target = (BLOCK, FUNCTION_VALUE) if callback else (READ, PARAM)
    # No extra index is needed unless the kind and flag both match.
    yield -1, (), (), (), (), None if callback else False
    yield 0, (), (), (), (), None
    yield 1, (node(source),), (), (), (), None
    yield 0, (node(PARAM, EXTRA),), (), (), (), False
    for flags in (0, 1, EXTRA - 1, EXTRA * 2):
        yield 0, (node(source, flags),), (), (), (), False
    # Slot zero is absent. Direct entries are one-based and must fit i32.
    nodes = (node(target), node(source, EXTRA | 1))
    for direct in ((), (1,), (1, 0), (1, 2), (1, 1 << 31), (1, I32)):
        yield 1, nodes, direct, ((1, 0),), (), None
    for origin, expected in ((0, True), (1, False), (2, None), (1 << 31, False), (I32, False)):
        yield 1, nodes, (0, 1), ((1, origin),), (), expected
    yield 1, nodes, (0, 2), ((0, 1), (1, 0)), (), True
    if not callback:
        return
    # A call without a symbol is a callback. Only a non-builtin function
    # symbol causes the second node lookup.
    for index in (I32, 1 << 31):
        yield 0, (node(CALL, EXTRA, index),), (), (), (), True
    nodes = (node(CALL, 0, 0), node(FUNCTION_VALUE))
    yield 0, nodes, (), (), (), None
    yield 0, (node(CALL, 0, 1),), (), (), (symbol(0, 1),), None
    for flags in (0, 64, 65, 73):
        yield 0, nodes, (), (), (symbol(2, flags),), False
    for flags in (1, 9):
        for value, expected in ((0, False), (1, True), (2, None), (I32, None),
                                (1 << 31, None), (MASK, False), (1 << 63, False)):
            yield 0, nodes, (), (), (symbol(value, flags),), expected


def binding(integer, symbol, following, flags=0):
    return (integer & MASK, flags, READ, 0, 0, 0, following & I32, 0, 0, 0, 0, symbol & I32)


OUT_OF_FUEL = object()
NARROWING_FAULT = object()


def chains(capture):
    # A missing named result is the literal -1. Reading a symbol
    # containing -1 instead produces a sign-extended i32.
    missing = False if capture else -1
    yield -1, 0, (), (), (), None if capture else missing
    yield 0, 0, (), (), (), None
    yield 0, 0, (node(READ),), (), (), missing
    yield 0, 0, (node(FUNCTION_VALUE, EXTRA),), (), (), None if capture else missing
    rows = (binding(6, 8, 2, EXTRA | 1), binding(5, 7, 0), binding(4, 9, -1))

    def start(index):
        return (0, 0, index & I32, 11) if capture else (0, 0, 11, index & I32)

    for direct in ((), (0,), (2,), (1 << 31,), (I32,)):
        yield 0, 7, rows, direct, (start(1),), None
    for index in (-1, 1 << 31, 3):
        yield 0, 7, rows, (1,), (start(index),), missing if index != 3 else None
    # Follow 1 -> 0 -> 2, including an exact-length traversal.
    for key, result in ((7, True), (8, True), (9, True), (4, False), (10, False)) if capture else (
            (5, 7), (6, 8), (4, 9), (7, -1), (10, -1)):
        yield 0, key, rows, (2,), (start(3), start(1)), result
    for symbol_id in (0, (1 << 31) - 1, 1 << 31, I32):
        wide = symbol_id if symbol_id < (1 << 31) else symbol_id | (MASK ^ I32)
        row = binding(-1, symbol_id, 1 << 31, EXTRA)
        yield 0, wide if capture else MASK, (row,), (1,), (start(0),), True if capture else wide
    # A hit must return before even a self-cycle or a missing next row.
    # A miss on the same input rejects the bad link or exhausts the walk.
    for following in (1, 0):
        row = binding(0, 1, following, EXTRA)
        yield 0, 1 if capture else 0, (row,), (1,), (start(0),), True if capture else 1
        yield 0, 9, (row,), (1,), (start(0),), None if following else OUT_OF_FUEL


def indirect_rows():
    def item(first=-1, following=-1, flags=EXTRA):
        return (0, flags, READ, 0, first & I32, 0, following & I32)

    yield 0, (), (), (), None
    yield -1, (item(),), (), (), None
    yield 0, (node(PARAM, EXTRA),), (), (), False
    yield 0, (item(flags=0),), (), (), False
    for direct in ((), (0,), (1 << 31,), (I32,), (2,)):
        yield 0, (item(),), direct, ((0, 0),), None
    rows = (item(), node(PARAM))
    for origin, expected in ((0, False), (1, True), (2, None), (I32, False), (1 << 31, False)):
        yield 0, rows, (1,), ((0, origin),), expected
    # When the first link is present, the root itself needs no extra.
    rows = (item(following=2), node(PARAM), item(), item(first=0))
    for origin, expected in ((0, False), (1, True), (I32, False), (4, None)):
        yield 3, rows, (1, 0, 2), ((0, 1), (2, origin)), expected
    yield 3, rows, (1, 0), ((0, 1),), None
    yield 3, rows, (1, 0, 0), ((0, 1),), None
    yield 0, (item(first=1),), (), (), None
    yield 1, (item(flags=0), item(first=0)), (), (), False
    yield 0, (item(first=0, following=0), node(PARAM)), (1,), ((0, 1),), OUT_OF_FUEL


def declarations():
    plain = node(PARAM)
    extra = node(PARAM, EXTRA)
    wrong = node(BLOCK, EXTRA)
    for start in (-1, -(1 << 63)):
        yield start, (), (), (), start & MASK
    yield 0, (), (), (), None
    yield 1, (plain,), (), (), None
    for flags in (0, 1, EXTRA - 1, EXTRA * 2):
        yield 0, (node(PARAM, flags),), (), (), 0
    for direct in ((), (1,), (1, 0), (1, 2), (1, 1 << 31), (1, I32)):
        yield 1, (plain, extra), direct, ((7, 0),), None
    for link in (I32, 1 << 31, 0, 2, (1 << 31) - 1):
        want = 1 if link >= 1 << 31 else 0 if link == 0 else None
        yield 1, (plain, extra), (0, 1), ((7, link),), want
    # A kind change ends the walk before another extra index is needed.
    yield 0, (extra, wrong), (1,), ((8, 1),), 0
    yield 0, (extra, extra), (1,), ((8, 1),), None
    for target, want in ((plain, 1), (wrong, 0), (extra, None)):
        yield 2, (extra, target, extra), (2, 0, 1), ((7, 0), (8, 1)), want
    # The counter bounds both a self-link and a loop of two nodes.
    for link in (0, 1):
        yield 0, (extra, extra), (1, 2), ((7, link), (8, 0)), OUT_OF_FUEL


def thread_answer(tables, start, answer):
    """Supply an answer for this exact borrowed record and declaration."""
    def pair(left, right):
        return wrap("Semantics_3a_Pair", left, right)

    def word(value):
        return wrap("Semantics_3a_Word", value)

    empty = record = wrap("Semantics_3a_EmptyRecord")
    for field, data in reversed(list(zip((4, 6, 7, 8), tables))):
        record = wrap("Semantics_3a_Field", field, wrap("Semantics_3a_Table", data), record)
    key = pair(record, pair(word(start), empty))
    return pair(pair(key, word(answer)), empty)


def hoist_indices():
    """Supply separate unwrap answers for the expression and the base of a member."""
    def row(kind, symbol=-1, left=-1, integer=0):
        return (integer, 0, kind, 0, 0, 0, 0, left & I32, 0, 0, 0, symbol & I32)

    def pair(a, b):
        return wrap("Semantics_3a_Pair", a, b)

    def entry(rows, hoists=((4, -1),), *, expr=0, replies=((0, 0),)):
        nodes = table(*rows)
        empty = answers = wrap("Semantics_3a_EmptyRecord")
        record = wrap("Semantics_3a_Field", 4, wrap("Semantics_3a_Table", nodes), empty)
        for arg, result in replies:
            given = pair(record, pair(wrap("Semantics_3a_Word", arg & MASK), empty))
            answers = pair(pair(given, wrap("Semantics_3a_Word", result & MASK)), answers)
        return nodes, table(*[(sym & I32, field & I32) for sym, field in hoists]), expr & MASK, answers

    name = row(17, 4)
    member = row(21, 0, 1)
    unary = row(18, left=1, integer=23)
    cycle = row(18, left=0, integer=23)
    # No call is made for an empty table, even on an invalid expression.
    for nodes in ((), (cycle,)):
        yield entry(nodes, (), replies=()), -1
        yield entry(nodes), None
    yield entry((), expr=-1, replies=((-1, -1),)), -1
    yield entry((unary,)), None
    yield entry((unary, cycle)), None
    yield entry((row(18, left=0, integer=12),)), -1  # Not a dereference.
    yield entry((name,), replies=((0, 1),)), None
    yield entry((name,), replies=((0, -1),)), -1
    yield entry((name,), ((4, -1), (4, 0), (4, -1), (9, -1))), 2
    yield entry((name,), ((4, 0), (9, -1))), -1
    for symbol in (-1, -(1 << 31), 0, 1, (1 << 31) - 1):
        yield entry((row(17, symbol),), ((symbol, -1),)), 0
    # Model cells range over naturals. This raw column cannot survive
    # widening to a signed word followed by narrowing back to i32.
    wide_name = (*name[:-1], 1 << 32)
    yield entry((wide_name,), ()), -1
    yield entry((wide_name,)), NARROWING_FAULT
    yield entry((member, wide_name), replies=((0, 0), (1, 1))), NARROWING_FAULT
    # Only a nonnegative field number needs the second call.
    yield entry((row(21, -1, 100),)), -1
    # An oversized field fails the signed test before the base is read.
    wide_field = (*member[:-1], 1 << 32)
    yield entry((wide_field,)), -1
    yield entry((member,)), None
    yield entry((member, row(18, left=1, integer=23))), None
    for result, want in ((1, 1), (-1, -1), (2, None)):
        yield entry((member, name), ((4, -1), (4, 0)), replies=((0, 0), (1, result))), want
    yield entry((member, member), replies=((0, 0), (1, 1))), -1
    # Dereference once on each side of the member node.
    nodes = (unary, row(21, 2, 2), row(18, left=3, integer=23), row(17, -2))
    for last, want in ((3, 1), (2, -1), (4, None)):
        yield entry(nodes, ((-2, -1), (-2, 2), (4, 2)), replies=((0, 1), (2, last))), want


def local_indices():
    """Test both slot lookups, with a known answer for just this type and width flag."""
    def pair(a, b):
        return wrap("Semantics_3a_Pair", a, b)

    def word(n):
        return wrap("Semantics_3a_Word", n & MASK)

    def entry(index=0, *, kind=17, symbol=0, base=0, slots=((0, 7, 1),),
              ty=0, tag=3, width=64, wide=False, code=126):
        nodes = table((0, 0, kind, 0, 0, 0, 0, 0, 0, 0, ty & I32, symbol & I32))
        types = table((tag, 0, width))
        body = table(*[(local, 0, key, 0, value) for key, local, value in slots])
        flag = wrap(str(wide))
        empty = wrap("Semantics_3a_EmptyRecord")
        record = wrap("Semantics_3a_Field", 5, wrap("Semantics_3a_Table", types), empty)
        key = pair(record, pair(word(ty), pair(wrap("Semantics_3a_Bit", flag), empty)))
        answers = pair(pair(key, word(code)), empty)
        return nodes, types, body, base & MASK, index & MASK, answers, flag

    for i in (-1, 1, -(1 << 63), (1 << 63) - 1):
        yield entry(i), None
    for options in ({"kind": 18}, {"symbol": -1}, {"symbol": -(1 << 31)}):
        yield entry(slots=(), **options), -1
    for base in (0, -1):
        yield entry(base=base, slots=()), None
    hit = entry()
    yield hit, 7
    # Keep the caller fixed and supply the same reply under a different
    # type table, type ID or width flag. None of those keys should hit.
    for other in (entry(tag=10), entry(ty=1), entry(wide=True)):
        yield (*hit[:-2], other[-2], hit[-1]), -1
    yield entry(slots=((0, 7, 0),)), -1
    yield entry(width=32, code=127), -1
    yield entry(tag=10), -1  # A function has the right Wasm code but is not an integer.
    for ty in (-1, 1):
        yield entry(ty=ty, code=0), -1
    # The last dense slot covers both sides of the interval.
    for symbol, answer in ((2, 91), (3, 73), (4, 1 << 40), (5, 91), ((1 << 31) - 1, 91)):
        yield entry(base=3, symbol=symbol, slots=((3, 73, 1), (4, 1 << 40, 1), (-1, 91, 1))), answer
    yield entry(base=(1 << 63) - 1, slots=((-1, 5, 1),)), 5
    # A collision in the last slot wraps to zero. Hit a key, find a
    # free slot, or exhaust the bound on a table with neither.
    for wide in (False, True):
        for key, value, answer in ((3, 1, 37), (-1, 0, -1), (7, 1, OUT_OF_FUEL)):
            slots = ((key, 37, value), (4, 11, 0), (5, 12, 0), (7, 71, 0))
            yield entry(base=-1, symbol=3, slots=slots, wide=wide), answer
    # With mask 2, the next position after 2 is 2. A free slot elsewhere
    # does not make the search finish.
    yield entry(base=-1, symbol=3, slots=((-1, 0, 0), (-1, 0, 0), (7, 71, 0))), OUT_OF_FUEL


def eligibility():
    """Exercise early exits, direct origins and matches throughout the scan."""
    def entry(index=1, *, flags=0, kind=3, right=0, symbol=0, owner=-1, token=0,
              source=0, library=0, direct=(), extras=(), specializations=()):
        row = (0, flags, kind, token & I32, 0, 0, 0, 0, right & I32, 0, 0, symbol & I32)
        return (table((0,) * 8 + (library,)), table((0,) * 6 + (source,)), table(row, row),
                table(), table(*[(j,) for j in direct]), table(*extras), table((0,) * 7 + (owner,)),
                table(*[(j,) for j in specializations]), index & MASK, wrap("Semantics_3a_EmptyRecord"))

    for i in (-1, 2, -(1 << 63), (1 << 63) - 1):
        yield entry(i), False
    # These first three exits need neither a valid symbol nor an extra row.
    for options in ({"kind": 4, "symbol": 1}, {"right": -1, "symbol": 1}, {"symbol": -1}):
        yield entry(flags=EXTRA, **options), False
    for options in ({"owner": 0}, {"library": 1}):
        yield entry(**options), False
    for flag in (128, 1 << 24, 1 << 39, 1 << 38, 1 << 16, 8, 1 << 20, 1 << 34):
        yield entry(flags=flag), False
    for token in (-1, 1):
        yield entry(token=token, source=1), True
    yield entry(source=1), None
    yield entry(symbol=1), None
    yield entry(0), True
    for direct in ((), (1,), (1, 0), (1, I32), (1, 2)):
        yield entry(flags=EXTRA, direct=direct, extras=((1, 0),)), None
    for origin in (0, 1, 1 << 31, I32):
        yield entry(flags=EXTRA, direct=(0, 1), extras=((1, origin),)), origin >= 1 << 31
    for ids in ((), (1,), (0, 2, 1), (0, 2, 3), (0, 1, 2)):
        yield entry(specializations=ids), 1 not in ids


def inputs(name):
    empty = wrap("Semantics_3a_EmptyRecord")
    if name == "cg_hoist_find":
        yield from hoist_indices()
        return
    if name == "cg_index_simple_local":
        yield from local_indices()
        return
    if name == "ws_fn_is_eligible":
        yield from eligibility()
        return
    if name == "node_layout_aux":
        wide = -(1 << 31)
        # Ordinary signed offsets need neither an ID nor an extra.
        for value in (wide + 1, -7, -1, 0, 1, (1 << 31) - 1):
            for i in (-1, 0, 8):
                yield (table(), table(), table(), i & MASK, value & I32, empty), value & MASK
        for i, direct, extras, answer in (
            (-1, [1], [4], None), (1, [1], [4], None), (0, [], [9], None),
            (0, [0], [9], None), (0, [I32], [9], None), (0, [1 << 31], [9], None),
            (0, [1], [], None), (0, [2], [4], None), (0, [1], [-1], MASK),
            (1, [2, 1], [0, 9], 0), (1, [0, 2], [5, 1 << 40], 1 << 40),
            (0, [2], [7, -(1 << 40)], (-1 << 40) & MASK),
        ):
            rows = table(*[(0, 1, 2, 3, 4, 5, n) for n in extras])
            yield (table(), table(*[(e,) for e in direct]), rows, i & MASK, wide & I32, empty), answer
        return
    if name in ("thread_queue_declaration", "cc_queue_declaration"):
        for i, nodes, direct, extras, answer in declarations():
            start = i & MASK
            tables = [table(*nodes), table(), table(*[(j,) for j in direct]), table(*extras)]
            known = empty
            if name == "cc_queue_declaration" and type(answer) is int:
                known = thread_answer(tables, start, answer)
            yield (*tables, start, known), answer
        return
    if name == "cc_inline_argument":
        for i, nodes, direct, extras, answer in indirect_rows():
            yield (table(*nodes), table(), table(*[(j,) for j in direct]), table(*extras),
                   i & MASK, empty), answer
        return
    if name in ("cg_named_result", "cc_has_capture"):
        for i, key, nodes, direct, extras, answer in chains(name == "cc_has_capture"):
            yield (table(*nodes), table(), table(*[(j,) for j in direct]), table(*extras),
                   i & MASK, key & MASK, empty), answer
        return
    callback = name == "cg_callback_expression"
    for i, nodes, direct, extras, symbols, answer in cases(callback):
        tables = [table(*nodes), table(), table(*[(j,) for j in direct]), table(*extras)]
        if callback:
            tables.append(table(*symbols))
        yield (*tables, i & MASK, empty), answer


def signed_links(book):
    # A missing link is represented by 32 set bits. The Wasm operands
    # are in stack order, with the right argument on top.
    def flag(x):
        return wrap("Wasm_3a_Flag", wrap(str(x)))

    budget = book.fuel, book.nodes
    try:
        for less in (True, False):
            op = wrap("Wasm_3a_LtS32" if less else "Wasm_3a_GeS32")
            missing = wrap("Wasm_3a_AllOnes32")
            for other in (False, True):
                book.fuel, book.nodes = budget
                answer = book.invoke("Wasm_3a_compare__slots", (op, flag(other), missing, 1 << 64))
                assert book.quote(answer) == book.quote(flag(less))
            for value in (0, 1, (1 << 31) - 1, 1 << 31, I32):
                book.fuel, book.nodes = budget
                bits = book.invoke("Bits_3a_digits", (32, value))
                test = wrap("Semantics_3a_SignedLt32" if less else "Semantics_3a_SignedGe32")
                zero = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", 0))
                answer = book.invoke("Semantics_3a_combine", (zero, test, bits))
                want = wrap("Semantics_3a_Bit", wrap(str((value >= 1 << 31) == less)))
                assert book.quote(answer) == book.quote(wrap("Semantics_3a_Good", want))
    finally:
        book.fuel, book.nodes = budget


def examples(book, name):
    if name == "cg_inline_argument":
        signed_links(book)
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, answer) in enumerate(inputs(name), 1):
            if answer is NARROWING_FAULT:
                # The cast faults even without the checks at the calls.
                for guard in (False, True):
                    book.fuel, book.nodes = fuel, size
                    actual = outcome(book, args, "Capture_3a_tree", guard=guard)
                    assert actual == book.quote(wrap("Semantics_3a_Fault"))
                answer = None  # The entry condition must reject it.
            if answer is OUT_OF_FUEL:
                book.fuel, book.nodes = fuel, size
                assert outcome(book, args, "Requires_3a_entry") == book.quote(wrap("Semantics_3a_Fault"))
                if name == "cg_index_simple_local":
                    for guard in (False, True):
                        book.fuel, book.nodes = fuel, size
                        actual = outcome(book, args, "Capture_3a_tree", guard=guard)
                        assert actual == book.quote(wrap("Semantics_3a_Fault"))
                continue
            for fn, want in (("Requires_3a_entry", answer is not None), ("Capture_3a_tree", answer)):
                if want is None:
                    continue
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                if type(want) is bool:
                    atom = wrap("Semantics_3a_Bit", wrap(str(want)))
                elif want == -1:
                    atom = wrap("Semantics_3a_Limit", wrap("True"), 0)
                else:
                    atom = wrap("Semantics_3a_Word", want)
                assert got == book.quote(wrap("Semantics_3a_Good", atom)), (name, count, fn, got.pretty(), want)
                if name in ("ws_fn_is_eligible", "cg_index_simple_local", "cg_hoist_find") and fn == "Capture_3a_tree":
                    book.fuel, book.nodes = fuel, size
                    assert outcome(book, args, fn, guard=True) == got
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "entries and complete lookups for", name)


def bundled_entries():
    """Entry and result of the bundled-host ABI query, including inlined calls."""
    from step_entries import rows

    def ty(kind, element=0, *, decl=-1, flags=4, size=293, array=0, storage=-1):
        return (kind, element, 0, decl, 0, flags, 0, size, 0, array, 0, storage)

    def inputs(*types, index=0, form="b", text=b".ByteSet.", start=1, end=8, source=0, library=1, token=0):
        sources = table((0,) * 8 + (library,))
        tokens = table((0, start % (1 << 32), end % (1 << 32), 0, 0, 0, source))
        return rows(*text), sources, tokens, table((0, 0, 0, token % (1 << 32))), table(*types), index & MASK, ord(form)

    ref = ty(7, 1)
    target = ty(8, decl=0)
    yield inputs(index=-1), False
    yield inputs(), None
    yield inputs(ref), None
    yield inputs(ty(6, 6), form="s"), True
    yield inputs(ty(6, 6, flags=0), form="s"), False
    yield inputs(*[ref] * 6, index=5, form="i"), True
    yield inputs(ref, form="i"), False
    yield inputs(ty(7, 6), *[target] * 6, form="p"), True
    yield inputs(ty(7, 1, flags=0), ty(5, 6, array=3, flags=0), form="o"), True
    yield inputs(ref, target), True
    yield inputs(ref, ty(8, decl=0, size=294)), False
    yield inputs(ref, ty(8, decl=1)), None
    yield inputs(ref, ty(8, decl=1), form="p"), False
    yield inputs(ref, target, token=-1), False
    yield inputs(ref, target, token=1), False
    yield inputs(ref, target, source=1), None
    yield inputs(ref, target, start=-1, library=0), False
    yield inputs(ref, target, start=-1), None
    yield inputs(ref, target, end=0), None
    yield inputs(ref, target, end=10), None
    for at in range(1, 8):
        text = bytearray(b".ByteSet.")
        text[at] ^= 1
        yield inputs(ref, target, text=text), False


def bundled_host_cases(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, answer) in enumerate(bundled_entries(), 1):
            book.fuel, book.nodes = fuel, size
            actual = outcome(book, args, "Requires_3a_entry")
            allowed = wrap("Semantics_3a_Bit", wrap(str(answer is not None)))
            assert actual == book.quote(wrap("Semantics_3a_Good", allowed)), (count, actual.pretty())
            if answer is not None:
                expected = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(answer))))
                for guard in (False, True):
                    book.fuel, book.nodes = fuel, size
                    got = outcome(book, args, "Capture_3a_tree", guard=guard)
                    assert got == book.quote(expected), (count, guard, got.pretty())
        print("Checked", count, "entries for cg_bundled_host_param")
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def bundled_host(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["proofs"] is None and set(receipt["claims"]) == {"defined"}
    assert {"translation", "preservation", "total", "satisfiable", "execution", "compiled", "certified"} <= set(receipt["checks"])
    assert not {"partial", "assumes"}.intersection(receipt)
    root = Path(__file__).resolve().parents[1]
    entry, *calls = json.loads((root / "examples/paths/cg_bundled_host_param.json").read_bytes())
    assert receipt["contracts"]["entry"] == entry
    assert {c["function"]: c["requires"] for c in receipt["contracts"]["calls"]} == {
        c["function"]: c["requires"] for c in calls
    }
    bundled_host_cases(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_body_uses(folder, 70)
    edits = [
        ("treat type zero as absent", "20014200590d004100", "20014200550d004100"),
        ("substitute i32 for i64", "0d0020014205512103", "0d0020014204512103"),
        ("allow the wrong slice element", "6a410810fd17410810fd172903004206510541000b047f200a", "6a410810fd17410810fd172903004205510541000b047f200a"),
        ("reject growable arrays", "290300420351", "290300420451"),
        ("allow mutable borrowed parameters", "10fd172903004204510d00", "10fd172903004200510d00"),
        ("use the wrong reference target", "10fd172903004206512103", "10fd172903004205512103"),
        ("mistake another kind for a struct", "290300420851", "290300420951"),
        ("reverse the byte comparison", "410110fd172d0000460d0041002107", "410110fd172d0000470d0041002107"),
        ("test for a different struct size", "29030042a50251", "29030042a40251"),
    ]
    changed_steps(folder, receipt, edits)
    reject_wasm(folder, receipt, edits, goal="Target.execution")


def declared_receiver(folder):
    """The separately proved library query still takes the declared mutable receiver."""
    ir, root, original = checked_rows(folder)
    entry = original.evidence["functions"][0]
    assert entry["function"] == "library_node" and ir["nodes"][root]["origin"] == -1
    assert entry["projected"]["name"] == "Program&" and "frozen_receiver" not in entry
    assert original.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(original.evidence, original.checked_rows, data)


def receiver_edits(folder, ir, original):
    """Keep the original annotation and the instance's read-only ABI distinct."""
    evidence = original.evidence
    helper, = (f for f in evidence["functions"] if "frozen_receiver" in f)
    callee = {"ws_fn_is_eligible": "library_node", "life_cycle_destination": "check_place_root"}[evidence["function"]]
    assert helper["function"] == callee and helper["frozen_receiver"] == "Program&"
    assert helper["projected"]["name"] == "const Program&"
    if callee == "check_place_root":
        loop, = helper["loops"]
        slot, field = loop["limit"][1:]
        assert capture.receiver_walk(helper)
        for invalid in ([], [loop, loop], [{**loop, "loops": [loop]}],
                        [{**loop, "limit": ["rows", slot + 1, field]}],
                        [{**loop, "limit": ["rows", slot, -1]}],
                        [{**loop, "limit": ["slice", slot, field]}]):
            assert not capture.receiver_walk({**helper, "loops": invalid})
        for change in ({"traversal": False}, {"writer": {}}, {"same": []}, {"span": slot},
                       {"walk": [slot, field]}, {"params": [*helper["params"], 5]}, {"results": [1]}):
            assert not capture.receiver_walk({**helper, **change})
    nodes = ir["nodes"]
    instance = nodes[helper["root"]]
    origin = nodes[instance["origin"]]
    old, new = (nodes[f["first"]] for f in (origin, instance))
    declared, resolved = (ir["types"][p["type_id"]] for p in (old, new))
    assert declared["flags"] == 0 and resolved["flags"] == 4
    base = nodes[nodes[new["left"]]["left"]]
    original_name = nodes[nodes[old["left"]]["left"]]
    record = nodes[helper["projected"]["declaration"]]
    symbols = ir["symbols"]
    name = ir["tokens"][base["token"]]
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    rows = original.checked_rows
    syntax.check_syntax(evidence, rows, data)

    def reject(program, checked, files, function=callee):
        try:
            syntax.check_syntax(program, checked, files)
        except ValueError as exc:
            assert f"{function} differs from checked syntax" in str(exc), exc
        else:
            raise AssertionError("accepted an unaccounted change in reference type")

    functions = [dict(f) for f in evidence["functions"]]
    del functions[helper["index"]]["frozen_receiver"]
    reject({**evidence, "functions": functions}, rows, data)
    # Clearing the origin and the const bit together makes the callee
    # look ordinary. The caller still declares a read-only Program.
    mutable = {**ir, "nodes": {**nodes, instance["id"]: dict(instance, origin=-1)},
               "types": {**ir["types"], resolved["id"]: dict(resolved, flags=0)}}
    changed = capture.capture_root(mutable, evidence["root"], general=True, known=dict(original.order))
    reject(changed.evidence, changed.checked_rows, data, evidence["function"])
    # Keep the token positions accurate so that the declaration comparison
    # itself must catch an added qualifier or a different record name.
    source = helper["source"]
    before = callee.encode() + b"(p: Program&,"
    assert data[source].count(before) == 1
    for wrong, word in ((b"const Program&", "Program"), (b"Checker&", "Checker")):
        changed = data[source].replace(before, before.replace(b"Program&", wrong))
        tokens = [dict(t) for t in rows["tokens"]]
        for t in tokens:
            if t["source"] == source and t["line"] == name["line"] and t["column"] >= name["column"]:
                t["column"] += len(wrong) - len(b"Program&")
                if t["id"] == name["id"]:
                    t["text"] = word
        reject(evidence, {**rows, "tokens": tokens}, {**data, source: changed})
    return [
        (origin, "origin", instance["id"]), (origin, "token", old["token"]),
        (symbols[origin["symbol"]], "owner", instance["id"]),
        (symbols[instance["symbol"]], "type_id", origin["type_id"]),
        (symbols[old["symbol"]], "type_id", resolved["id"]),
        (symbols[new["symbol"]], "name_token", origin["token"]),
        (symbols[record["symbol"]], "node", instance["id"]),
        (symbols[record["symbol"]], "flags", 4),
        (symbols[record["symbol"]], "type_id", 5),
        (ir["types"][origin["type_id"]], "element", 1 if helper["results"] == [5] else 5),
        (nodes[origin["right"]], "token", old["token"]),
        (old, "token", origin["token"]), (nodes[old["next"]], "type_id", 4),
        (declared, "flags", 4), (declared, "element", 5), (declared, "size", 8),
        (nodes[old["left"]], "flags", 4), (nodes[new["left"]], "kind", 38),
        (original_name, "symbol", -1), (base, "symbol", origin["symbol"]), (base, "type_id", 5),
    ]


def source_literals(folder, original, changes):
    """Keep token locations current while changing the source behind each checked literal."""
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    evidence, rows = original.evidence, original.checked_rows
    syntax.check_syntax(evidence, rows, data)
    source = evidence["functions"][0]["source"]
    text = data[source]
    for function, prefix, old, new in changes:
        assert text.count(prefix + old) == 1
        at = text.index(prefix + old) + len(prefix)
        line, column = 1 + text.count(b"\n", 0, at), at - text.rfind(b"\n", 0, at)
        tokens = [dict(t) for t in rows["tokens"]]
        token, = (t for t in tokens if (t["source"], t["line"], t["column"]) == (source, line, column))
        assert token["text"] == old.decode()
        token["text"] = new.decode()
        changed = text.replace(prefix + old, prefix + new)
        try:
            syntax.check_syntax(evidence, {**rows, "tokens": tokens}, {**data, source: changed})
        except ValueError as exc:
            assert f"{function} differs from checked syntax" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed literal in {function}")


def check_source(folder):
    ir, root, original = checked_rows(folder)
    name = original.evidence["function"]
    assert original.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    # Corrupt each operator and index in the caller and its inlined helpers.
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (19, 22)]
    counts = {"node_layout_aux": 24, "cg_inline_argument": 34, "cg_callback_expression": 45,
              "cc_has_capture": 30, "cg_named_result": 35, "cc_inline_argument": 39,
              "thread_queue_declaration": 32, "cc_queue_declaration": 32, "ws_fn_is_eligible": 56,
              "cg_index_simple_local": 58, "life_cycle_destination": 48, "cg_hoist_find": 26}
    assert len(edits) == counts[name]
    if name in ("ws_fn_is_eligible", "life_cycle_destination"):
        edits.extend(receiver_edits(folder, ir, original))
    if name == "cg_index_simple_local":
        source_literals(folder, original, [
            (name, b"cg_wasm_type(p, r.type_id) == ", b"0x7e", b"0x7f"),
            ("cg_slot_at", b"return f.slots.len - ", b"1", b"2"),
            ("cg_slot_probe", b"f.slots[at].symbol != symbol { at = (at + ", b"1", b"2"),
        ])
    if name == "cg_hoist_find":
        source_literals(folder, original, [
            (name, b"if f.hoists.len == ", b"0", b"1"),
            (name, b"var field = -", b"1", b"2"),
            (name, b"sym = n.symbol; }\n    else if n.kind == N_MEMBER && n.symbol >= ", b"0", b"1"),
            (name, b"var i = f.hoists.len;\n    while i > ", b"0", b"1"),
        ])
    if name == "cc_queue_declaration":
        # The wrapper has no indexing of its own. Also unlink its call,
        # its parameter declarations and each of the forwarded values.
        nodes = ir["nodes"]
        param = nodes[nodes[root]["first"]]
        block = nodes[nodes[root]["right"]]
        call = nodes[nodes[block["first"]]["first"]]
        arg = nodes[call["first"]]
        edits.extend((n, "symbol", -1) for n in (
            param, nodes[param["next"]], call, nodes[call["left"]], arg, nodes[arg["next"]]))
    reject_ir(ir, root, edits, general=original.evidence.get("general", False), known=dict(original.order))


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    wrapper = name == "cc_queue_declaration"
    known = ["node_extra_slot", "+thread_queue_declaration"] if wrapper else ["node_extra_slot"]
    if name == "cg_index_simple_local":
        known = ["cg_wasm_type"]
    if name == "cg_hoist_find":
        known = ["cg_hoist_unwrap"]
    assert receipt["known"] == known and "partial" not in receipt
    assert {"calls", "execution", "total", "satisfiable"} <= receipt["checks"].keys()
    rules = receipt["contracts"]["calls"]
    if name in ("cg_index_simple_local", "cg_hoist_find"):
        file = "tables/unwrap/cg_hoist_unwrap.json" if name == "cg_hoist_find" else "loops/cg_slot_at.json"
        path = Path(__file__).resolve().parents[1] / "examples" / file
        assert {r["function"]: r["requires"] for r in rules} == {
            r["function"]: r["requires"] for r in json.loads(path.read_bytes())}
    elif wrapper:
        rule, = rules
        assert rule["function"] == "thread_queue_declaration"
        assert rule["requires"] == receipt["contracts"]["entry"]["requires"]
    elif name == "node_layout_aux":
        path = Path(__file__).resolve().parents[1] / "examples/tables/probe/requires.json"
        rule, = rules
        assert rule["function"] == "node_extra_slot"
        assert rule["requires"] == json.loads(path.read_bytes())[0]["requires"]
    else:
        calls = {rule["function"]: rule["requires"] for rule in rules}
        accessor = {"cc_has_capture": "node_captures", "cg_named_result": "node_named_results"}
        helper = accessor.get(name, "node_origin")
        if name == "ws_fn_is_eligible":
            library = Path(__file__).resolve().parents[1] / "examples/loops/library_node.json"
            assert calls.pop("library_node") == json.loads(library.read_bytes())[0]["requires"]
        assert calls.keys() == {"node_extra_slot", helper}
        assert calls["node_extra_slot"][0] == "linear-table"
        path = Path(__file__).resolve().parents[1] / "examples" / "loops" / (helper + ".json")
        entry = next(rule for rule in json.loads(path.read_bytes()) if rule["function"] == helper)
        assert calls[helper] == entry["requires"]
    check_source(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "node_layout_aux": [
            ("use the next offset as the sentinel", "42808080807851", "42818080807851"),
            ("swap the wide and narrow cases", "8078510d00", "8078520d00"),
            ("compare without sign extension", "2002ac4280", "2002ad4280"),
            ("return a zero-extended offset", "2002ac2103", "2002ad2103"),
            ("read the previous field of the extra", "41186a410810fd17", "41106a410810fd17"),
        ],
        "cg_inline_argument": [
            ("skip node zero", "590d0041", "550d0041"),
            ("test for a block", "420a51047f", "420b51047f"),
            ("replace the absent origin with zero", "427fa72103", "4200a72103"),
            ("require a different origin kind", "4204510541", "4205510541"),
        ],
        "cg_callback_expression": [
            ("test for a read", "420b51047f", "420a51047f"),
            ("invert the origin kind test", "5121020c", "5221020c"),
            ("treat symbol zero as absent", "4e0d0041", "4a0d0041"),
            ("invert the function flag test", "0151047f", "0152047f"),
            ("skip symbol node zero", "59054100", "55054100"),
        ],
        "cc_has_capture": [
            ("use the adjacent flag bit", "4280808080808020834200", "4280808080808010834200"),
            ("stop before binding zero", "480d0102", "4c0d0102"),
            ("invert the symbol test", "0251450d", "0252450d"),
            ("return true at the end", "410021030c", "410121030c"),
        ],
        "cg_named_result": [
            ("skip function zero", "53047f41", "57047f41"),
            ("change the function value tag", "422b510b45", "422a510b45"),
            ("invert the ordinal test", "0251450d", "0252450d"),
            ("return zero for a missing result", "0b427f2103", "0b42002103"),
        ],
        "cc_inline_argument": [
            ("change the required node kind", "420a510d00", "420b510d00"),
            ("skip a first binding of zero", "4e0d0020", "4a0d0020"),
            ("stop before binding zero", "480d0120", "4c0d0120"),
            ("invert the parameter test", "520b450d", "510b450d"),
        ],
        "cg_hoist_find": [
            ("change the empty table result", "420051450d00427f", "420051450d00427e"),
            ("skip node zero", "20044200590d00", "20044200550d00"),
            ("change the field sentinel for a name", "427f2104427f2105", "427f2104427e2105"),
            ("look for a different member kind", "4215520d00", "4216520d00"),
            ("skip field zero", "4100480d00", "41004c0d00"),
            ("unwrap the field instead of the left operand", "41246a410410fd", "41346a410410fd"),
            ("stop before row zero", "20064200570d01", "20064201570d01"),
            ("invert the symbol test", "2004a746047f", "2004a747047f"),
            ("invert the field test", "2005a7460541", "2005a7470541"),
            ("return the symbol instead of the row", "200621030c03", "200421030c03"),
        ],
        "cg_index_simple_local": [
            ("accept a different node kind", "421151047f", "421051047f"),
            ("skip symbol zero", "41004e0541", "41004a0541"),
            ("add the slot base", "2903007d210b", "2903007c210b"),
            ("stop at a collision for the value flag", "200a520541", "200a510541"),
            ("require a different Wasm type", "42fe005105", "42ff005105"),
            ("require a different type kind", "4203510541", "4204510541"),
            ("stop at a collision for the local", "2005520541", "2005510541"),
            ("read the slot symbol as its local", "29030021030c01", "29031021030c01"),
        ],
        "ws_fn_is_eligible": [
            ("skip node zero", "2002420053047f", "2002420057047f"),
            ("test a different kind", "4203520d00", "4204520d00"),
            ("invert the flags test", "834200510d00", "834200520d00"),
            ("reject owner minus one", "290300420059047f", "290300427f59047f"),
            ("treat a missing token as a library", "2d00000541000b2104", "2d00000541010b2104"),
            ("allow origin zero", "41004e450d00", "41004a450d00"),
            ("reject a different specialization", "2903002002520d00", "2903002002510d00"),
        ],
        "thread_queue_declaration": [
            ("exclude declaration zero", "2003420059047f", "2003420055047f"),
            ("exclude an origin of zero", "41004e0541000b", "41004a0541000b"),
            ("break on equal kinds", "28020047450d00", "28020046450d00"),
            ("return the initial declaration", "200321020c000b20020b", "200121020c000b20020b"),
        ],
        "cc_queue_declaration": [
            ("use the default result for the declaration", "2000200110", "2000200210"),
            ("ignore the returned declaration", "21020c000b20020b", "21020c000b20010b"),
        ],
    }
    direct = ("node_layout_aux", "cg_inline_argument", "cg_callback_expression", "cc_queue_declaration")
    goal = "Target.execution" if name in direct else "runs*"
    reject_wasm(folder, receipt, changes[name], goal=goal)
    if name in ("ws_fn_is_eligible", "cg_index_simple_local", "cg_hoist_find"):
        changed_steps(folder, receipt, changes[name], oracle="loop_functions.mjs")
