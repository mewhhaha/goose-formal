"""Evaluate the opener, cache exchange, link walk, and final writeback."""
import json
import sys

from changes import changed_steps, checked_rows, reject_body_uses, reject_ir, reject_stale_source, reject_wasm
from counting_rows import budgets
from image_owner import atom, bit, pair
from proof_terms import wrap
from step_entries import MINUS_ONE, outcome, rows


EXHAUSTED = object()


def cases():
    work = ((51, 1), (52, 2), (53, -1))
    main, other = (3, 1, 1), (0, 1, 1)
    state = main, other
    # None denotes an invalid row. Exhausting the traversal budget also faults the entry test.
    for index, value in ((0, 51), (1, 52)):
        yield work, 0, index, state, value, state
        yield work, -1, index, state, -1, state
        yield work, 3, index, state, None, state
    yield work, 2, 1, state, -1, state
    # Swapping before a hit or a missing item changes both triples.
    yield work, 0, 2, state, 53, ((0, 2, 2), main)
    yield work, 0, 3, state, -1, (other, main)
    yield work, 0, -1, state, 51, ((0, -1, 0), main)
    yield work, 0, 2, (other, main), 53, ((0, 2, 2), main)
    yield work, 0, 2, ((0, -1, 2), main), 53, ((0, 2, 2), main)
    yield work, 0, 2, ((0, 3, 2), main), 53, ((0, 2, 2), main)
    yield work, 0, 2, ((0, 2, 3), main), None, state
    yield work, 0, 2, (main, (0, 1, 3)), None, state
    yield work, 1, 2, state, -1, state
    yield work, 1, -1, state, 52, ((1, -1, 1), main)
    yield work, -1, 3, state, -1, state
    yield work, 3, 2, state, 53, ((3, 2, 2), other)
    last = (1 << 63) - 1
    yield work, 0, last, ((0, last, 2), main), 53, ((0, last, 2), main)
    cycle = ((51, 1), (52, 0))
    cold = ((-1, -1, -1), main)
    yield cycle, 0, 2, cold, 51, ((0, 2, 0), cold[0])
    yield cycle, 0, 3, cold, EXHAUSTED, cold


def entries(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes

    def words(values):
        return tuple(v & MINUS_ONE for v in values)

    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for j, (work, first, index, (main, other), result, (a, b)) in enumerate(cases(), 1):
            table = rows(*(rows(*words(row)) for row in work))
            args = (table, *words((*main, *other, first, index)))
            book.fuel, book.nodes = fuel, size
            test = outcome(book, args, "Requires_3a_entry")
            expected = atom("Good", bit(result is not None))
            if result is EXHAUSTED:
                expected = atom("Fault")
            assert test == book.quote(expected), (j, test.pretty())
            want = atom("Fault")
            if result not in (None, EXHAUSTED):
                fields = atom("EmptyRecord")
                for i, v in reversed(list(enumerate(words((*a, *b)), 93))):
                    fields = atom("Field", i, atom("Word", v), fields)
                fields = atom("Field", 55, atom("Table", table), fields)
                value = atom("Limit", wrap("True"), 0) if result == -1 else atom("Word", result)
                want = atom("Good", pair(value, fields))
            book.fuel, book.nodes = fuel, size
            got = outcome(book, args, "Capture_3a_tree")
            assert got == book.quote(want), (j, got.pretty(), book.quote(want).pretty())
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", j, "list lookups, permissions and both cache entries")


EDITS = [
    ("first fast path", "024200520d0002", "024200510d0002"),
    ("second fast path", "024201520d0002", "024201510d0002"),
    ("skip a valid second row", "04024020044200590d00427f21030c", "04024020044200550d00427f21030c"),
    ("exchange guard on the primary key", "29030052054100", "29030051054100"),
    ("exchange guard on the secondary key", "fd17290300510541000b45", "fd17290300520541000b45"),
    ("backup key from the wrong field", "0a200a410810fd1720063703002000418814", "0a200a410810fd1720073703002000418814"),
    ("resume on a different list", "fd17290300510541000b04", "fd17290300520541000b04"),
    ("forget position zero", "00420059054100", "00420055054100"),
    ("ignore an exact hit", "00200257054100", "00200253054100"),
    ("drop link zero", "044200530d0120", "044200570d0120"),
    ("walk one row too far", "052002590d0120", "052002550d0120"),
    ("follow value as next", "04a74104746a411010fd1741086a410810fd17410810fd17", "04a74104746a411010fd1741006a410810fd17410810fd17"),
    ("stride of two", "200542017c21", "200542027c21"),
    ("save item as position", "210a20022105", "210a20042105"),
    ("save position as item", "210a20042105", "210a20022105"),
    ("read with the wrong stride", "ac02108418000b2005a72004a74104746a411010fd17410810fd1741", "ac02108418000b2005a72004a74103746a411010fd17410810fd1741"),
]


def controls(folder):
    ir, root, capture = checked_rows(folder)
    entry, = capture.evidence["functions"]
    assert entry["loops"] == [{"limit": ["rows", 0, 55], "loops": []}]
    assert capture.reading == "+" and entry["receiver"] == 0
    reject_body_uses(folder, 117)
    nodes = ir["nodes"].values()
    expressions = [(n, "type_id", -1) for n in nodes if n["kind"] in (12, 19, 22)]
    stores = [(n, "integer", -1) for n in nodes if n["kind"] == 36]
    literals = [(n, "integer", 2) for n in nodes if n["kind"] == 12]
    assert len(expressions) == 43 and len(stores) == len(literals) == 16
    reject_ir(ir, root, expressions + stores + literals, general=True)
    # Dropping one cache-field assignment leaves a well-typed program,
    # but it no longer agrees with the checked source.
    writes = {n["id"]: n["next"] for n in nodes
              if n["kind"] == 36 and ir["nodes"][n["left"]]["kind"] == 21}
    skipped = [(n, link, writes[n[link]]) for n in nodes for link in ("first", "next") if n[link] in writes]
    assert len(skipped) == len(writes) == 12
    reject_stale_source(folder, ir, root, capture, skipped)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["general"] and "partial" not in receipt
    assert {"satisfiable", "total", "compiled"} <= set(receipt["checks"])
    controls(folder)
    budgets(folder, receipt, entries)
    changed_steps(folder, receipt, EDITS, allow_abort=True, oracle="list_cached.mjs")
    reject_wasm(folder, receipt, EDITS, "BACKEND.initial_code_same")
