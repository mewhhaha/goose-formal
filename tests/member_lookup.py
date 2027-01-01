"""Member-chain tests for the entry guard, known comparison and returned ordinal."""
import json
import sys
from pathlib import Path

from changes import changed_steps, reject_stale_source, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MINUS_ONE, outcome, rows


def cases():
    mask = (1 << 32) - 1
    pad = 1 << 19
    text = rows(97, 98, 99)
    empty = atom("EmptyRecord")
    tokens = table((0, 0, 2, 12, 0, 0, 0, 1),
                   (0, 1, 3, 12, 0, 0, 0, 1),
                   (0, 0, 2, 13, 0, 0, 0, 1),
                   (0, 0, 2, 0, 0, 0, 0, 1),
                   (0, 0, 2, 12, 0, 0, 0, 2),
                   (0, 2, 1, 0, 0, 0, 0, 1))
    program = atom("Field", 0, atom("View", 0, 3, text), atom("Field", 3, atom("Table", tokens), empty))

    def case(chain, tok, result, *, first=0, skip=False, yes=None, reverse=False, allowed=True, guarded=None):
        def link(token, flags, nxt):
            return 0, flags, 0, token & mask, 0, 0, nxt & mask
        nodes = table(*(link(*row) for row in chain))
        answers = empty
        if yes is not None:
            a, b = (tok, yes) if reverse else (yes, tok)
            args = pair(program, pair(atom("Word", a & MINUS_ONE), pair(atom("Word", b & MINUS_ONE), empty)))
            answers = pair(pair(args, bit(True)), empty)
        args = text, tokens, nodes, first & MINUS_ONE, tok & MINUS_ONE, wrap(str(skip)), answers
        def value(result):
            if result is None:
                return atom("Fault")
            at, ordinal = result
            chosen = atom("Limit", wrap("True"), 0) if at == -1 else atom("Word", at)
            return atom("Good", pair(chosen, atom("Word", ordinal)))
        return args, allowed, value(result), value(result) if guarded is None else guarded

    a = [(2, 0, 2), (1, 0, -1), (0, pad, 1)]
    yield case([], 0, (-1, 0), first=-1)
    yield case([], -2, (-1, 0), first=-(1 << 63))
    yield case([], 0, None, allowed=False)
    yield case(a, 0, (2, 1))
    yield case(a, 0, (1, 2), skip=True)
    yield case(a, 0, (1, 2), skip=True, yes=2)
    yield case(a, 2, (0, 0), skip=True)
    yield case([(4, 0, 1), (-1, 0, -2)], 0, (-1, 2))
    yield case([(6, pad, -1)], 0, (-1, 1), skip=True)
    yield case([(6, pad, -1)], 0, None, allowed=False)
    yield case([(2, 0, 3)], 0, None, allowed=False)
    yield case([(2, 0, 0)], 0, None, allowed=None)
    # A reply is specific to both tokens in order. Change just that key
    # or the padding policy to bypass an otherwise matching reply.
    for tok in (3, 4, -1, 6):
        yield case(a, tok, (-1, 3))
        yield case(a, tok, (1, 2), yes=1)
        yield case(a, tok, (-1, 3), yes=1, reverse=True)
        yield case(a, tok, (2, 1), yes=0)
        yield case(a, tok, (-1, 3), yes=0, skip=True)
    # The unguarded source uses the supplied answer. The call guard
    # refuses a malformed token span before that answer can be used.
    yield case([(5, 0, -1)], 3, (0, 0), yes=5, allowed=False, guarded=atom("Fault"))
    yield case([(5, 0, -1)], 5, (0, 0), yes=5)


def entries(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for j, (args, allowed, result, guarded) in enumerate(cases(), 1):
            required = atom("Fault") if allowed is None else atom("Good", bit(allowed))
            for name, guard, expected in (("Requires_3a_entry", False, required),
                                          ("Capture_3a_tree", False, result),
                                          ("Capture_3a_tree", True, guarded)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, name, guard=guard)
                want = book.quote(expected)
                assert got == want, (j, name, guard, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", j, "member chains, call permissions and both result words")


def results(book):
    """The ordinal is the top i64 slot. The sentinel stays in its compact form."""
    def wasm(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    def verify(expected, *slots):
        stack = wasm("EmptyStack")
        for slot in reversed(slots):
            stack = wasm("Push", slot, stack)
        got = book.quote(book.invoke("Wasm_3a_result", (stack,)))
        assert got == book.quote(expected), got.pretty()

    for sign in (False, True):
        for bits in (0, 1, 63):
            sentinel = wasm("Limit", wrap(str(sign)), bits)
            for n in (0, 4):
                ordinal = wasm("Long", n)
                boundary = atom("Limit", wrap(str(sign)), bits)
                verify(atom("Good", pair(boundary, atom("Word", n))), ordinal, sentinel)
                verify(atom("Fault"), sentinel, ordinal)
                verify(atom("Fault"), ordinal, sentinel, ordinal)
                verify(atom("Fault"), wasm("Small", n), sentinel)
                verify(atom("Fault"), ordinal, wasm("Unknown"))
    verify(atom("Good", pair(atom("Word", 2), atom("Word", 7))), wasm("Long", 7), wasm("Long", 2))
    # A missing canonical key can leave two i32 constants for le_s.
    # Both constants are flags, and compare_slots takes the right one first.
    for a in (False, True):
        for b in (False, True):
            left, right = wasm("Flag", wrap(str(a))), wasm("Flag", wrap(str(b)))
            for op, answer in (("Eq32", a == b), ("Ne32", a != b),
                               ("Lt32", a < b), ("LtS32", a < b),
                               ("Gt32", a > b), ("GtS32", a > b),
                               ("Le32", a <= b), ("LeS32", a <= b),
                               ("Ge32", a >= b), ("GeS32", a >= b)):
                args = wasm(op), right, left, 0
                actual = book.quote(book.invoke("Wasm_3a_compare__slots", args))
                assert actual == book.quote(wasm("Flag", wrap(str(answer)))), (op, a, b, actual.pretty())
            for op, other in (("Add32", left), ("LeS32", wasm("Unknown"))):
                args = wasm(op), right, other, 0
                actual = book.quote(book.invoke("Wasm_3a_compare__slots", args))
                assert actual == book.quote(wasm("Unknown")), (op, a, b, actual.pretty())
    print("Checked member result types, order and all constant i32 comparisons")


EDITS = [
    ("ignore candidate token zero", "02420059047f20", "02420055047f20"),
    ("treat the first missing token as present", "42208853054100", "42208857054100"),
    ("read non-identifiers as identifiers", "0000ad4201510541000b45", "0000ad4201520541000b45"),
    ("end the walk at node zero", "064200530d0120", "064200570d0120"),
    ("skip the adjacent flag bit", "004280802083", "004280801083"),
    ("skip ordinary rows", "834200520d010b", "834200510d010b"),
    ("read kind as row token", "fd1741146a41", "fd1741106a41"),
    ("take the direct path for key zero", "0a41004c0d0020", "0a4100480d0020"),
    ("ignore name token zero", "0f41004e047f20", "0f41004a047f20"),
    ("reverse the key match", "00200a46054100", "00200a47054100"),
    ("reverse the field identifier check", "0000ad4201510541000b21", "0000ad4201520541000b21"),
    ("use the list head instead of the search token", "0fac2002107f", "0fac2001107f"),
    ("publish the ordinal twice", "0d0020062104", "0d0020072104"),
    ("publish the node twice", "062104200721050c", "062104200621050c"),
    ("advance by two", "200742017c21", "200742027c21"),
    ("return zero on a miss", "0b0b427f2104", "0b0b42002104"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["general"] and "partial" not in receipt
    assert receipt["known"] == ["same_name"]
    assert {"satisfiable", "calls", "total", "compiled"} <= set(receipt["checks"])
    # The call permission must continue to be the one that same_name proves.
    _, called = json.loads((folder / "contracts.json").read_bytes())
    rule = Path(__file__).parents[1] / "examples/tokens/same/conditions.json"
    assert called == json.loads(rule.read_bytes())[0]
    ir, root, capture, body = reject_body_uses(folder, 50)
    entry, same = capture.evidence["functions"]
    assert capture.reading == "+" and entry["results"] == [5, 5]
    assert entry["loops"] == [{"limit": ["rows", 0, 4], "loops": []}]
    assert same["function"] == "same_name" and same["known"]["shape"] == "S.Truth{}"
    types = [(n, "type_id", -1) for n in body if n["kind"] in (12, 19, 22)]
    assignments = [(n, "integer", -1) for n in body if n["kind"] == 36]
    numbers = [(n, "integer", 2) for n in body if n["kind"] == 12]
    assert (len(types), len(assignments), len(numbers)) == (29, 2, 9)
    opposite = {37: 38, 38: 37, 39: 40, 40: 39, 41: 42, 42: 41, 52: 53, 53: 52}
    operators = [(n, "integer", opposite[n["integer"]]) for n in body
                 if n["kind"] == 19 and n["integer"] in opposite]
    assert len(operators) == 14
    reject_ir(ir, root, types + assignments + numbers + operators, general=True, known=dict(capture.order))
    # Dropping the ordinal increment still yields a well-typed loop.
    advance, = [n for n in body if n["kind"] == 36 and n["integer"] == 26]
    step, = [n for n in body if n["next"] == advance["id"]]
    reject_stale_source(folder, ir, root, capture, [(step, "next", advance["next"])])
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    entries(book)
    results(book)
    changed_steps(folder, receipt, EDITS, allow_abort=True, oracle="member_lookup.mjs")
    # The first mismatch can be in a branch leading into the walk.
    # Check every execution lemma that depends on the quoted code.
    reject_wasm(folder, receipt, EDITS, "runs*")
