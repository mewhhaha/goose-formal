"""Check the two invalid-token scans and the four literal comparisons."""
import json
import sys

from changes import changed_steps, reached, reject_body_uses, reject_wasm, users_of_code
from closed_terms import DifferenceBook
from proof_terms import wrap
from stack_scan import seq, table
from step_entries import MINUS_ONE, outcome
from trusted import reference


def examples(book):
    def atom(tag, *values):
        return wrap("Semantics_3a_" + tag, *values)

    def bit(value):
        return atom("Bit", wrap(str(value)))

    def pair(a, b):
        return atom("Pair", a, b)

    def view(data):
        return atom("View", 0, len(data), seq(data))

    def fields(*items):
        record = atom("EmptyRecord")
        for key, value in reversed(items):
            record = atom("Field", key, value, record)
        return record

    def case(want, kinds, word=b"", *, at=0, stop=None, accepted=True, damaged=False, first=False):
        # The answer key includes the projected program, the current
        # token, its kind and half-angle flag, and the annotation text.
        text = b"deprecated/" + word
        rows = [(0, 0, 10 + (len(text) if first else 0), 0, 0, 0, 0, 1)]
        rows += [(0, 11, len(text) + int(damaged), 0, 0, 0, 0, k) for k in kinds]
        tokens = table(*rows)
        cursor = fields((1, atom("Word", at & MINUS_ONE)), (4, atom("Word", 1)), (9, bit(False)))
        program = fields((0, view(text)), (3, atom("Table", tokens)))
        key = pair(program, pair(cursor, pair(view(b"deprecated"), fields())))
        answers = pair(pair(key, bit(accepted)), fields())
        end = len(rows) if stop is None else stop
        args = seq(text), tokens, at & MINUS_ONE, end, 1, wrap("False"), answers
        return args, want

    cases = [
        case(False, []), case(False, [255]), case(False, [255, 4, 255]),
        case(False, [61], accepted=False), case(False, [61], stop=1),
        case(False, [255, 4, 255, 61], stop=4),
        case(True, [255, 255, 4, 255, 255, 61]),
        case(False, [4, 4, 61]), case(False, [66]),
        case(None, [61], stop=3), case(None, [61], at=-1),
        case(None, [1], first=True), case(None, [255, 1], b"coro", damaged=True),
        case(None, [4, 255, 1], b"coro", damaged=True),
        case(False, [4, 255, 1], b"coro", damaged=True, stop=3),
    ]
    cases.extend(case(True, [k]) for k in (61, 62, 63, 64, 65, 68))
    for word in (b"inline", b"checkfree", b"trusted", b"coro"):
        cases.extend([case(True, [1], word), case(True, [255, 4, 255, 1], word),
                      case(False, [1], word[:-1] + b"!"), case(False, [1], word + b"!")])
    before, fuel, nodes = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(before, 20000))
        for i, (args, expected) in enumerate(cases):
            book.fuel, book.nodes = fuel, nodes
            entry = outcome(book, args, "Requires_3a_entry")
            assert entry == book.quote(atom("Good", bit(expected is not None))), (i, entry.pretty())
            if expected is not None:
                for guard in (False, True):
                    book.fuel, book.nodes = fuel, nodes
                    value = outcome(book, args, "Capture_3a_tree", guard=guard)
                    assert value == book.quote(atom("Good", bit(expected))), (i, guard, value.pretty())
    finally:
        sys.setrecursionlimit(before)
        book.fuel, book.nodes = fuel, nodes
    print("Checked", len(cases), "lookahead conditions and parser results")


EDITS = [
    ("accept a missing annotation", "10d5020d00410021020c", "10d5020d00410121020c"),
    ("skip the first candidate", "030042017c211402", "030042027c211402"),
    ("compare the wrong diagnostic tag", "0000ad4204510541", "0000ad4205510541"),
    ("stop after the first invalid token", "42017c21140c000b0b02", "42027c21140c000b0b02"),
    ("start two rows past the message", "00201442017c2114", "00201442027c2114"),
    ("skip an extra invalid token after the message", "42017c21140c000b0b0b", "42027c21140c000b0b0b"),
    ("read a declaration at the end", "00530d0041002102", "00570d0041002102"),
    ("drop recursive declarations", "10ad42c100510d00", "10ad42c300510d00"),
    ("exchange the export decision", "10ad423f520d010b", "10ad423f510d010b"),
    ("check text on a different kind", "10ad420151047f20", "10ad420251047f20"),
    ("invert byte equality for inline", "2d0000460d0041002105", "2d0000470d0041002105"),
    ("invert byte equality for checkfree", "2d0000460d0041002108", "2d0000470d0041002108"),
    ("invert byte equality for trusted", "2d0000460d004100210b", "2d0000470d004100210b"),
    ("invert byte equality for coro", "2d0000460d004100210e", "2d0000470d004100210e"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["general"] and "partial" not in receipt
    assert {"total", "satisfiable", "calls", "compiled"} <= set(receipt["checks"])
    reject_body_uses(folder, 70)
    book = (folder / "Proof.bendtt").read_text()
    examples(DifferenceBook(book))
    changed_steps(folder, receipt, EDITS, oracle="deprecated.mjs")
    # A changed instruction can fail a starting lemma before runs itself.
    # Require every candidate to contribute to the execution theorem.
    proof = reference.declarations(book)
    steps = {name for name in users_of_code(proof, "Target_3a_code")
             if name.startswith("BACKEND_3a_runs")}
    assert steps and steps <= reached(proof, ["Target_3a_execution"])
    reject_wasm(folder, receipt, EDITS, goal="runs*")
