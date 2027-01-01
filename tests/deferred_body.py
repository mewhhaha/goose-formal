"""Check the brace walk, appended block, and exact cursor returned by parse_defer_body."""
import json
import sys
from pathlib import Path

from changes import changed_steps, reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MINUS_ONE, outcome


def examples(book):
    def fields(*items):
        record = atom("EmptyRecord")
        for key, value in reversed(items):
            record = atom("Field", key, value, record)
        return record

    def word(n):
        return atom("Word", n & MINUS_ONE)

    def tokens(kinds):
        return table(*[(0, 0, 0, 0, 0, 0, 0, k, 0) for k in kinds])

    def case(kinds, result=None, *, start=0, stop=None, namespace=-1, lookahead=None,
             half=True, invalid=False, existing=False):
        end = len(kinds) if stop is None else stop
        stream = tokens(kinds)
        cursor = tokens(kinds if lookahead is None else lookahead)
        before = [list(range(14))] if existing else []
        args = (stream, table(*before), start & MINUS_ONE, end & MINUS_ONE,
                cursor, 19, wrap(str(half)), namespace & MINUS_ONE)
        if invalid:
            return args, None
        if result is None:
            number = atom("Limit", wrap("True"), 0)
            pos, tag, nodes = start, 19, before
        else:
            pos, tag = result
            half = False
            number = word(len(before))
            row = [start + 1, 1 << 42, 11, start] + [0xffffffff] * 10
            row[7] = namespace & 0xffffffff
            nodes = [*before, row]
        program = fields((3, atom("Table", stream)), (4, atom("Table", table(*nodes))))
        state = fields((1, word(pos)), (2, word(end)), (3, atom("Table", cursor)),
                       (4, word(tag)), (9, bit(half)), (10, word(namespace)))
        return args, pair(number, pair(program, state))

    cases = [
        case([]), case([0]), case([9]), case([9, 0, 10]), case([10, 9]),
        case([9, 1, 10], stop=2), case([9, 10], (1, 10)), case([101, 10], (1, 10)),
        case([9, 10, 5], (2, 5)), case([9, 10, 5], (2, 7), lookahead=[9, 10, 7]),
        case([9, 9, 10, 10, 5], (4, 5), half=False, existing=True),
        case([8, 9, 101, 10, 10, 255, 7], (6, 7), start=1, namespace=73, existing=True),
        case([9, 10, 255, 255], (3, 255), namespace=-(1 << 31)),
        case([9, 10, 255, 255, 11], (4, 11), namespace=(1 << 31) - 1),
        case([9, 10, 5], (1, 10), stop=2), case([9, 10], (1, 8), lookahead=[7, 8]),
        case([9, 10], start=-1, invalid=True), case([9, 10], start=2, stop=1, invalid=True),
        case([9, 10], stop=3, invalid=True), case([9, 10], lookahead=[9], invalid=True),
        case([9, 10], namespace=1 << 31, invalid=True),
        case([9, 10], namespace=-(1 << 31) - 1, invalid=True),
    ]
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
                    assert value == book.quote(atom("Good", expected)), (i, guard, value.pretty())
    finally:
        sys.setrecursionlimit(before)
        book.fuel, book.nodes = fuel, nodes
    print("Checked", len(cases), "deferred bodies, nodes and cursor results")


CHANGES = [
    ("initial depth", "4200210620052107", "4201210620052107"),
    ("ordinary opener", "200cad4209510d00", "200cad4208510d00"),
    ("lazy opener", "200cad42e500520d01", "200cad42e400520d01"),
    ("nesting increment", "200642017c21060c01", "200642027c21060c01"),
    ("closing brace", "200cad420a520d00", "200cad420b520d00"),
    ("stop at a nested close", "20064200520d00200b", "20064200510d00200b"),
    ("end of input", "200cad4200520d00427f2102", "200cad4201520d00427f2102"),
    ("skip a token", "200742017c21070c00", "200742027c21070c00"),
    ("missing body", "0b427f21020c010b2000", "0b420021020c010b2000"),
    ("wrong block kind", "410b210f200e4104", "410c210f200e4104"),
    ("deferred flag bit", "42808080808080012106", "42808080808080022106"),
    ("first body position", "200542017c2105200b", "200542027c2105200b"),
    ("namespace column", "41246a410410fd17210b", "41206a410410fd17210b"),
    ("cursor reset", "210c4100210d200c410110fd17200d3a00002005", "210c4101210d200c410110fd17200d3a00002005"),
    ("returned node", "20041a200321020c000b", "20041a200421020c000b"),
]


def check(folder):
    folder = Path(folder)
    receipt = json.loads((folder / "receipt.json").read_bytes())
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_body_uses(folder, 54)
    changed_steps(folder, receipt, CHANGES)
    reject_wasm(folder, receipt, CHANGES, goal="runs*")
