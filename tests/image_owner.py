"""Check both outcomes of the short-circuit and the type table after each call."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def atom(name, *args):
    return wrap("Semantics_3a_" + name, *args)


def bit(value):
    return atom("Bit", wrap(str(value)))


def pair(x, y):
    return atom("Pair", x, y)


def fields(types, nodes=None):
    value = atom("Field", 5, atom("Table", types), atom("EmptyRecord"))
    if nodes is not None:
        value = atom("Field", 4, atom("Table", nodes), value)
    return value


def reply(nodes, before, key, frozen, answer, after):
    rest = atom("EmptyRecord")
    args = pair(fields(before, nodes), pair(atom("Word", key), pair(bit(frozen), rest)))
    return pair(pair(args, pair(bit(answer), fields(after))), rest)


def layout(kind=8, declaration=-1, first=-1, tail=-1, memo=0):
    row = [0] * 24
    row[0], row[3], row[4], row[16], row[23] = kind, declaration, first, tail, memo
    return tuple(row)


def link(next_id=-1, type_id=-1):
    row = [0] * 14
    row[6], row[10] = next_id & 0xFFFFFFFF, type_id & 0xFFFFFFFF
    return tuple(row)


def samples():
    # 0 terminates, 1 reaches itself, 2 and 3 lead to another type.
    nodes = table(link(), link(1, 13), link(0, 14), link(-1, 15))
    prefix = [layout(1)] * 13

    def types(*rows):
        return table(*prefix, *rows)

    def case(before, current, *, key=13, frozen=False, byte=False, image=False, allowed=True):
        # The second helper must receive the new table, even on a miss.
        # An answer on the old table would yield both the wrong bit and rows.
        key %= 1 << 64
        final = types(layout(memo=51), layout(1))
        first = reply(nodes, before, key, frozen, byte, current)
        second = reply(nodes, current, key, frozen, image, final)
        args = (nodes, before, key, first, second, wrap(str(frozen)))
        result = pair(bit(byte or image), fields(current if byte else final, nodes))
        return args, result if allowed else None

    simple = types(layout(first=2))
    stop = types(layout(memo=1))
    path = types(layout(tail=2), layout(tail=3), layout(1))
    for frozen in (False, True):
        for byte in (False, True):
            for image in (False, True):
                yield case(simple, path, frozen=frozen, byte=byte, image=image)
    for key in (-1, 0, 12):
        yield case(table(), table(), key=key)
    yield case(simple, path, key=14, allowed=False)
    yield case(simple, types(layout(tail=0)), image=True)
    yield case(types(layout(first=8)), stop, allowed=False)
    yield case(types(layout(first=1)), stop, allowed=False)
    yield case(types(layout(declaration=4)), stop, byte=True, allowed=False)
    # A bad tail is irrelevant on success. A changed declaration or field
    # list is checked only if the second call actually takes that path.
    for bad in (layout(tail=4), layout(tail=1), layout(declaration=5), layout(first=1)):
        broken = types(bad)
        yield case(simple, broken, byte=True)
        yield case(simple, broken, allowed=False)
    yield case(types(layout(tail=1)), stop, image=True)
    yield case(simple, types(layout(tail=2), layout(first=1)), allowed=False)
    yield case(simple, types(layout(tail=2), layout(tail=1)), allowed=False)
    yield case(simple, types(layout(tail=2), layout(1, first=1)), image=True)


def region_samples():
    nodes = table(link(), link(1, 13), link(0, 14), link(-1, 15))
    prefix = [layout(1)] * 13

    def types(*rows):
        return table(*prefix, *rows)

    def array(mode, count):
        row = list(layout(5))
        row[9], row[2] = mode, count
        return tuple(row)

    before = types(layout(tail=2), layout(tail=3), layout(1))
    first = types(layout(memo=1))
    second = types(layout(memo=2))
    final = types(layout(9, memo=4))

    def case(start=before, mid=first, last=second, *, key=13, frozen=False, direct=False,
             frame=False, byte=False, image=False, enum=False, allowed=True):
        # The three table writers have distinct answer maps. The final
        # predicate receives just the types left by the record test.
        key %= 1 << 64
        frame_call = reply(nodes, start, key, frozen, frame, mid)
        byte_call = reply(nodes, mid, key, frozen, byte, last)
        image_call = reply(nodes, last, key, frozen, image, final)
        rest = atom("EmptyRecord")
        enum_call = pair(pair(pair(fields(final), pair(atom("Word", key), rest)), bit(enum)), rest)
        args = (nodes, start, key, frame_call, byte_call, enum_call, image_call, wrap(str(frozen)))
        changed = start if direct else mid if frame else last if byte else final
        answer = pair(bit(direct or frame or byte or image or enum), fields(changed, nodes))
        return args, answer if allowed else None

    for frozen in (False, True):
        for frame in (False, True):
            for byte in (False, True):
                for image in (False, True):
                    for enum in (False, True):
                        yield case(frame=frame, byte=byte, image=image, enum=enum, frozen=frozen)
    for mode in (0, 1, 2, 3, 4):
        for count in (-1, 0):
            direct = mode in (1, 3, 4) or (mode == 2 and count < 0)
            yield case(types(array(mode, count)), direct=direct)
    for key in (-1, 0, 12):
        yield case(table(), table(), table(), key=key)
    # A missing type is not a frame. The next predicate still needs a
    # row once the frame answer is false and the key is at least 13.
    yield case(table(), table(), frame=True)
    yield case(table(), table(), allowed=False)
    for bad in (layout(tail=4), layout(tail=1), layout(declaration=9), layout(first=1)):
        broken = types(bad)
        yield case(broken, frame=True, allowed=False)
        yield case(before, broken, frame=True)
        yield case(before, first, broken, byte=True)
        yield case(before, first, broken, allowed=False)
    yield case(before, types(layout(first=1)), image=True, allowed=False)
    yield case(before, types(layout(declaration=4)), byte=True, allowed=False)
    yield case(before, first, types(layout(tail=2), layout(tail=3), layout(1)), enum=True)


def examples(book, name):
    cases = {"cg_region_value": region_samples, "cg_image_owner": samples}[name]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            guard = outcome(book, args, "Requires_3a_entry")
            good = book.quote(atom("Good", bit(True)))
            assert (guard == good) == (expected is not None), (count, guard.brief())
            if expected is not None:
                book.fuel, book.nodes = fuel, size
                answer = outcome(book, args, "Capture_3a_tree")
                assert answer == book.quote(atom("Good", expected)), (count, answer.brief())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "short circuits, memo writes and type walks for", name)


def check_source(folder):
    ir, root, original = checked_rows(folder)
    assert original.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    nodes = ir["nodes"]
    edits = []

    def calls(expr):
        if expr["kind"] == 19:
            calls(nodes[expr["left"]])
            calls(nodes[expr["right"]])
            return
        assert expr["kind"] == 20
        owner = nodes[expr["first"]]
        index = nodes[owner["next"]]
        edits.extend((part, "symbol", -1) for part in (expr, nodes[expr["left"]], owner, index))
        edits.extend([(owner, "type_id", -1), (index, "type_id", -1)])

    # Also visit the inlined image test inside the region query.
    bodies = {f["function"]: f["root"] for f in original.evidence["functions"]}
    for name in ("cg_region_value", "cg_image_owner"):
        if name in bodies:
            returned = nodes[nodes[nodes[bodies[name]]["right"]]["first"]]
            assert returned["kind"] == 33
            calls(nodes[returned["first"]])
    assert len(edits) == (36 if "cg_region_value" in bodies else 12)
    if "cg_owner" in bodies:
        # The array kind and count determine which lookups are needed.
        block = nodes[nodes[bodies["cg_owner"]]["right"]]
        binding = nodes[nodes[block["first"]]["next"]]
        assert binding["kind"] == 10
        result = nodes[nodes[binding["next"]]["first"]]
        limited = nodes[result["right"]]
        count = nodes[nodes[limited["right"]]["left"]]
        for field in (nodes[binding["right"]], count):
            assert field["kind"] == 21
            edits.append((field, "symbol", -1))
    reject_ir(ir, root, edits, known=dict(original.order))


def forwarded_landing(book):
    # The helper returns one changed field. Its caller has a preceding
    # field and a stack operand that neither result may overwrite.
    def wasm(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    def cells(value, tail):
        return wasm("Cell", 16, wasm("Long", 3), wasm("Cell", 24, wasm("Long", value), tail))

    def single(item):
        return wrap("Con", item, wrap("Nil"))

    tail = wasm("Cell", 32, wasm("Flag", wrap("True")), wasm("Unknown"))
    stack = wasm("Push", wasm("Long", 77), wasm("EmptyStack"))
    borrowed = wasm("Cell", 24, wasm("Long", 4), wasm("Unknown"))
    updated = atom("Field", 5, atom("Word", 4), atom("EmptyRecord"))

    def land(result):
        value = book.invoke("Wasm_3a_land__whole", (result, cells(2, tail), single(24), single(0), stack))
        return book.quote(value)

    for scalar, value in (
        (wasm("Flag", wrap("True")), bit(True)),
        (wasm("Flag", wrap("False")), bit(False)),
        (wasm("Long", 42), atom("Word", 42)),
    ):
        answer = book.invoke("Wasm_3a_procedure__result",
                             (wasm("Push", scalar, wasm("EmptyStack")), borrowed, single(5)))
        assert book.quote(answer) == book.quote(atom("Good", pair(value, updated)))
        assert land(answer) == book.quote(wasm("Landed", cells(4, tail), wasm("Push", scalar, stack)))
    assert land(atom("Good", updated)) == book.quote(wasm("Landed", cells(4, tail), stack))
    assert land(atom("Fault")) == book.quote(wasm("NoLanding"))
    assert land(atom("Good", pair(updated, updated))) == book.quote(wasm("NoLanding"))


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    region = name == "cg_region_value"
    known = {"cg_byte_record", "cg_record_image"}
    calls = set(known)
    if region:
        known.update(("cg_frame_owner", "cg_enum_image"))
        calls.update(("cg_frame_owner", "cg_image_owner"))
    assert set(receipt["known"]) == known and "partial" not in receipt
    assert {"calls", "execution", "total", "satisfiable"} <= receipt["checks"].keys()
    assert {rule["function"] for rule in receipt["contracts"]["calls"]} == calls
    check_source(folder)
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    if region:
        forwarded_landing(book)
    examples(book, name)
    changes = [
        ("skip the first non-builtin type", "200b420d53", "200b420e53"),
        ("classify variable arrays as fixed", "200a420151047f", "200a420051047f"),
        ("accept nonnegative limits", "172903004200530541", "172903004200590541"),
        ("skip the frame test", "200110d40e0b", "200110b4130b"),
        ("ask for the saved image first", "200a10a013047f", "200a10b413047f"),
        ("return false for a byte record", "10a013047f4101", "10a013047f4100"),
        ("repeat the byte test", "200a10b4130b", "200a10a0130b"),
        ("ask for a record in place of an enum", "200110a9130b", "200110b4130b"),
    ] if region else [
        ("call cg_record_image instead of cg_byte_record", "200110a013047f", "200110b413047f"),
        ("return false for a byte record", "047f410105", "047f410005"),
        ("repeat cg_byte_record on a miss", "052000200110b413", "052000200110a013"),
    ]
    reject_wasm(folder, receipt, changes, goal="BACKEND.compiled")
