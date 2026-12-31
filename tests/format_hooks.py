"""Check the scan position, symbol filters and nested comparisons in the hook search."""
import json
from pathlib import Path
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from record_entries import MOD, HIGH, atom, bit, word
from stack_scan import seq, table
from step_entries import outcome
from trusted import capture


def examples(book):
    """Check the original source and model, including the entry condition and call rule."""
    saved = sys.getrecursionlimit(), book.fuel, book.nodes
    low = -(1 << 63)

    def symbol(token, *, node=0, owner=-1, flags=0):
        return token, 0, node, 0, 0, flags, 0, owner

    match = symbol(0)
    builtin = symbol(0, flags=65)
    bad = symbol(3)
    tokens = [(1, 7), (0, 5), (0, 7), (3, 2), (-1, 0), (0, -1), (0, 8)]
    rows = table(*[(0, lo % (1 << 32), hi % (1 << 32)) for lo, hi in tokens])

    def check(symbols, cursor, seen, answer, *, text=b"!format", admitted=True):
        book.fuel, book.nodes = saved[1:]
        args = seq(text), rows, table(*symbols), cursor % MOD, wrap(str(seen))
        if answer is None:
            want = atom("Fault")
            admitted = False
        else:
            end, found = answer
            state = atom("Field", 5, word(end), atom("Field", 6, bit(found), atom("EmptyRecord")))
            want = atom("Good", atom("Pair", bit(found), state))
        expected = book.quote(want)
        given = outcome(book, args, "Requires_3a_entry")
        assert given == book.quote(atom("Good", bit(admitted))), (symbols, cursor, seen, given.pretty())
        assert outcome(book, args, "Capture_3a_tree", guard=True) == expected
        assert outcome(book, args, "Capture_3a_tree") == expected
        assert book.quote(book.invoke("Model_3a_run", args)) == expected

    try:
        sys.setrecursionlimit(max(30000, saved[0]))
        check([], 0, False, (0, False))
        for i in (-1, low):
            check([match], i, False, None)
            check([bad], i, True, (i, True))
        for i in (1, 2, HIGH):
            check([bad], i, False, (i, False))
        # Skip a negative node, a nonnegative owner and unrecognized token numbers.
        check([symbol(3, node=-1), symbol(3, owner=0), match], 0, False, (3, True))
        check([symbol(-1), symbol(len(tokens)), symbol(HIGH), symbol(low)], 0, False, (4, False))
        check([symbol(1), symbol(2), match, match], 0, False, (3, True))
        check([builtin, match], 0, False, (2, True))
        check([symbol(0, flags=64), symbol(0, flags=-1)], 0, False, (2, False))
        check([symbol(0, node=HIGH, owner=low, flags=-65)], 0, False, (1, True))
        check([bad, match], 1, False, (2, True))
        # The suffix contract rejects a bad row after the hit. The source stops early.
        check([match, bad], 0, False, (1, True), admitted=False)
        # Reversed, signed-negative and out-of-bounds views all fail on a read.
        for token in range(3, len(tokens)):
            check([symbol(token)], 0, False, None)
        # The built-in exclusion comes after the token read.
        check([symbol(3, flags=64)], 0, False, None)
        for offset in range(1, 7):
            text = bytearray(b"!format")
            text[offset] ^= 1
            check([match, symbol(1)], 0, False, (2, False), text=text)
    finally:
        limit, book.fuel, book.nodes = saved
        sys.setrecursionlimit(limit)


def comparison_controls(original):
    """Keep dynamic lengths and reads from other slices out of the byte rule."""
    from copy import deepcopy
    from types import SimpleNamespace

    from proof_loops import Loop, LoopBook, Plan, comparison_width
    from proof_terms import Term

    assert comparison_width(original) == 6
    functions = deepcopy(original.evidence["functions"])
    sample = SimpleNamespace(emission=original.emission, evidence={"functions": functions})
    first, second = [fn["loops"][0] for fn in functions[2:]]
    for unsupported in (0, 9):
        first["bound"][1][1] = second["bound"][1][1] = unsupported
        assert comparison_width(sample) == 0
    second["bound"][1][1] = 6
    first["bound"][1][1] = 5
    assert comparison_width(sample) == 0
    second["bound"][1][1] = 5
    assert comparison_width(sample) == 5
    first["bound"][2][1] = 2
    assert comparison_width(sample) == 0
    first["bound"][2][1] = 1
    first["limit"][0] = "rows"
    assert comparison_width(sample) == 0

    plan = Plan(LoopBook(""), None)
    plan.comparison_width = comparison_width(original)
    search = Loop(plan, {}, "answers", "Bool", {})
    number = lambda n: Term("#", (n,))
    compare = lambda op, a, b: Term("Cmp.is__" + op, (Term("Nat.cmp", (a, b)),))
    lo, hi, data, other = (Term("$" + name) for name in ("lo", "hi", "data", "other"))
    size = Term("Semantics_3a_count", (data,))
    length = compare("eq", Term("Nat.sub", (hi, lo)), number(6))
    end = compare("le", hi, size)

    def read(offset, start=lo, bound=size):
        return search.literal_byte(compare("lt", Term("Nat.add", (start, offset)), bound))

    search.seen = {length: ("len", "True", "Bool"), end: ("end", "True", "Bool")}
    for i in range(6):
        assert read(number(i)) is not None
    assert read(number(6)) is None and read(other) is None
    assert read(number(0), start=other) is None
    assert read(number(0), bound=Term(size.name, (other,))) is None
    for premise in (end, length):
        fact = search.seen.pop(premise)
        assert read(number(0)) is None
        search.seen[premise] = fact[0], "False", "Bool"
        assert read(number(0)) is None
        search.seen[premise] = fact


def controls(folder):
    ir, root, original = checked_rows(folder)
    comparison_controls(original)
    functions = original.evidence["functions"]
    _, token, *helpers = functions
    assert [f["function"] for f in functions] == ["check_has_format_hooks", "token_is", "same_bytes", "same_bytes"]
    # The source has two calls to same_bytes in token_is. Both receive
    # the same six-byte literal from the outer scan and need a final test.
    outer, inner = capture.query_loops(functions)
    assert outer == [(("rows", 2), [("callee", token["root"])])]
    assert inner[token["root"]] == [("callee", f["root"]) for f in helpers]
    for helper in helpers:
        assert inner[helper["root"]] == [(("sum", ("literal", 6), ("literal", 1)), [])]
    nodes = ir["nodes"]
    loop = nodes[nodes[nodes[root]["right"]]["first"]]
    test = nodes[nodes[loop["left"]]["right"]]
    index = nodes[nodes[loop["right"]]["first"]]
    advance = nodes[index["next"]]
    borrow = nodes[advance["next"]]
    branch = nodes[borrow["next"]]
    assign = nodes[nodes[branch["right"]]["first"]]
    condition = nodes[branch["left"]]
    name = nodes[condition["left"]]
    fields = nodes[name["left"]]
    flags = nodes[condition["right"]]
    call = nodes[name["right"]]
    program = nodes[call["first"]]
    literal = nodes[nodes[program["next"]]["next"]]
    assert literal["kind"] == 14 and literal["next"] == -1
    reject_ir(ir, root, [
        (loop, "kind", 29), (test, "integer", 40), (nodes[test["right"]], "first", -1),
        (advance, "integer", 36), (nodes[advance["right"]], "integer", 2),
        (borrow, "flags", borrow["flags"] | 1), (nodes[borrow["right"]], "integer", 23),
        (nodes[fields["left"]], "integer", 41), (nodes[fields["right"]], "integer", 42),
        (literal, "type_id", 5), (nodes[flags["left"]], "integer", 50),
        (flags, "integer", 38), (assign, "integer", 26), (nodes[loop["next"]], "first", -1),
    ])


MUTATIONS = [
    ("end comparison", "200b200c4220885a", "200b200c42208856"),
    ("advance", "42017c210c200641", "42027c210c200641"),
    ("symbol stride", "200ba741f0006c", "200ba741e0006c"),
    ("node", "200641f00010fd1741106a", "200641f00010fd1741186a"),
    ("owner", "200641f00010fd1741386a", "200641f00010fd1741306a"),
    ("token stride", "200ba74105746a", "200ba74104746a"),
    ("comparison end", "200d200e5a0d01", "200d200e560d01"),
    ("equal bytes", "2d0000460d0041002105", "2d0000470d0041002105"),
    ("builtin mask", "42c00083420051", "42c10083420051"),
    ("found", "4101210720064101", "4100210720064101"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert "partial" not in receipt
    assert {"calls", "satisfiable", "total", "execution"} <= receipt["checks"].keys()
    spec, = json.loads((Path(__file__).resolve().parents[1] / "examples/tokens/is/conditions.json").read_bytes())
    assert receipt["contracts"]["calls"] == [{"index": 1, **spec}]
    controls(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    # The prefix proof connects the exact code to the loop induction.
    reject_wasm(folder, receipt, MUTATIONS, "BACKEND.runs_loop0_started")
