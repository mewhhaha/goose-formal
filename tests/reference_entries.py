"""Check the reference gate and the exact slot used for the bounded query."""
import json
import sys
from pathlib import Path

from bounded_entries import KNOWN, answer, row
from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, fields, pair
from stack_scan import table
from step_entries import MINUS_ONE, outcome


def sample(bits, ready=False, *, kind=7, element=1, length=-1, flags=0, key=1, index=0,
           bad_decl=False, clear=False, misbind=0):
    empty = atom("EmptyRecord")
    nodes = table((0, 0, 0, 0, -1, *([0] * 9)))
    ref = list(row(kind, -1, 0, 0))
    ref[1], ref[5], ref[11] = element, flags, length
    data = row(8 if bad_decl else 3, 77 if bad_decl else -1, key, 0x8021 | (bits << 6))
    types = table(ref, data)
    after = table() if clear else table(row(3, 0, 0, 4096))
    query = answer(types, table() if misbind == 2 else nodes, 0 if misbind == 1 else 1, ready, after)
    args = nodes, types, index, empty, empty, query, empty, empty, empty
    if index >= 1 << 63 or index == 0 and (kind != 7 or length >= 0 or flags & 2):
        return "skip", args, pair(bit(False), fields(types, nodes))
    if index != 0 or element != 1 or key != 1 or not bits or bad_decl and bits != 2:
        return "reject", args, None
    if bits == 2:
        return "flat", args, pair(bit(True), fields(types, nodes))
    if misbind:
        return "default", args, pair(bit(False), fields(table(), nodes))
    return "self", args, pair(bit(ready), fields(after, nodes))


def cases():
    for bits in range(4):
        for ready in (True, False):
            for args in ({}, {"bad_decl": True}, {"clear": True}, {"key": 0}, {"length": -2, "flags": 4},
                         {"misbind": 1}, {"misbind": 2}):
                yield sample(bits, ready, **args)
    # A rejected element is never read behind a closed reference gate.
    for key in (0, 1):
        for element in (1, 2, -1):
            for args in ({"kind": 3}, {"flags": 2}, {"flags": 6}, {"length": 0}, {"length": 1}, {}):
                yield sample(2, True, element=element, key=key, **args)
    for index in (2, 1 << 31, 1 << 63, MINUS_ONE):
        yield sample(2, True, index=index)


def requirements(scope):
    root = Path(__file__).resolve().parents[1] / "examples"
    rows = json.loads((root / "known/cc_bounded_relative_image.json").read_bytes())
    rules = {c["function"]: c["requires"] for c in scope["calls"]}
    assert len(rows) == len(rules) == len(scope["calls"]) == 12
    assert rules == {c["function"]: c["requires"] for c in rows}
    types = ["field", "p", "types"]

    def cell(column):
        return ["cell", types, "id", column]

    reference = ["&&", ["==", cell("kind"), 7], ["signed<", cell("length_storage"), 0]]
    plain = ["&&", reference, ["==", ["mask", 64, cell("flags"), 2], 0]]
    element = ["with-key", "id", cell("element"), rules["cc_bounded_relative_image"]]
    access = ["&&", ["<", "id", ["len", types]], ["if", plain, element, True]]
    assert scope["entry"]["requires"] == ["if", ["signed>=", "id", 0], access, True]


def examples(book):
    recursion, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(recursion, 50000))
        counts = {}
        for count, (path, args, expected) in enumerate(cases(), 1):
            counts[path] = counts.get(path, 0) + 1
            book.fuel, book.nodes = fuel, size
            actual = outcome(book, args, "Requires_3a_entry")
            assert actual == book.quote(atom("Good", bit(expected is not None))), (count, path, actual.pretty())
            if expected is None:
                continue
            wanted = book.quote(atom("Good", expected))
            for guarded in (False, True):
                book.fuel, book.nodes = fuel, size
                result = outcome(book, args, "Capture_3a_tree", guard=guarded)
                assert result == wanted, (count, path, guarded, result.pretty())
            book.fuel, book.nodes = fuel, size
            model = book.quote(book.invoke("Model_3a_run", args))
            assert model == wanted, (count, path, model.pretty())
        assert counts == {"reject": 31, "self": 12, "default": 8, "flat": 13, "skip": 32}
        print("Checked", count, "flat reference entries", counts)
    finally:
        sys.setrecursionlimit(recursion)
        book.fuel, book.nodes = fuel, size


def suspended_round():
    """Find the nested scan before unpacking its result through three continuations."""
    from proof_loops import Loop, LoopBook, Plan, var
    from proof_terms import FUNCTION, Term

    book = LoopBook("")
    book.opaque.add("Semantics_3a_image")
    plan = Plan(book, {})
    plan.narrow = True
    loop = Loop(plan, {}, "runs", "S.Value", {})
    value = var("value")

    def scan(rounds):
        tree = Term("Goose_3a_descend", (rounds, Term("#", (0,)), var("body")))
        return Term("Goose_3a_execute", (tree, var("env"), var("policy")))

    def chain(head, result=value):
        return Term("Semantics_3a_chain", (head, Term(FUNCTION, (value, result))))

    def seq(head, rest=value):
        return Term("Semantics_3a_seq", (head, rest))

    ready = scan(Term(".Succ", (var("left"),)))
    nested = chain(chain(chain(seq(seq(ready)))))
    assert loop.waiting_answer(nested) == ready
    assert loop.waiting_answer(chain(seq(ready))) == ready
    assert loop.waiting_answer(chain(seq(chain(ready)))) == ready
    assert loop.waiting_answer(chain(chain(scan(var("rounds"))))) is None
    assert loop.waiting_answer(chain(value, ready)) is None
    assert loop.waiting_answer(chain(seq(value, ready))) is None
    plan.narrow = False
    assert loop.waiting_answer(nested) is None
    plan.narrow = True
    book.opaque.clear()
    assert loop.waiting_answer(nested) is None


def check(folder):
    suspended_round()
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "cc_flat_image_reference" and "partial" not in receipt
    assert {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    assert set(receipt["known"]) == KNOWN
    requirements(receipt["contracts"])
    reject_body_uses(folder, 22)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, receipt, [
        ("skip the first type row", "420059047f", "420055047f"),
        ("test the wrong reference kind", "420751054100", "420651054100"),
        ("query a zero-length stored reference", "420053054100", "420057054100"),
        ("skip the optional-bit guard", "420283420051", "420483420051"),
        ("look up the wrong element and lose its memo update", "41086a410810fd17", "41106a410810fd17"),
        ("discard a true flat result", "047f4101", "047f4100"),
        ("repeat the flat query on a self miss", "200610f015", "200610f615"),
        ("return a stale Boolean", "20030541000b2102", "20020541000b2102"),
    ], goal="runs_start*")
