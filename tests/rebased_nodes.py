"""Check the rebased Node, including all untouched fields and the two different bases."""
import json
import sys

from built_records import result_scope
from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from step_entries import outcome
from trusted import contracts


CHANGES = [
    ("reserve a larger frame", "2300220d41c0006a", "2300220d41c1006a"),
    ("copy one extra byte", "201041c00010fd1741c000fc0a", "201041c00010fd1741c100fc0a"),
    ("swap the node base", "210f2002a72110", "210f2001a72110"),
    ("check another node kind", "280200ac42015141ff01", "280200ac42025141ff01"),
    ("test a neighboring deferred flag", "4280808080808001834200", "4280808080808002834200"),
    ("wrong sign mask", "20172016421fa775417f7371", "20172016421ea775417f7371"),
    ("subtract the token offset", "417f73716a21040c", "417f73716b21040c"),
    ("use tokens for ordinary left children", "0c010b2010210a0b", "0c010b200f210a0b"),
    ("test an adjacent name kind", "280200ac4226510b", "280200ac4225510b"),
    ("change the integer offset", "29030020017c2118", "29030020027c2118"),
    ("read the other local for aux", "280200200f6a2105", "28020020106a2105"),
    ("return the frame", "0b20032104200d240020040b", "0b200e2104200d240020040b"),
]


def record(fields):
    result = wrap("Semantics_3a_EmptyRecord")
    for key, value in reversed(list(enumerate(fields))):
        result = wrap("Semantics_3a_Field", key, wrap("Semantics_3a_Word", value), result)
    return wrap("Semantics_3a_Good", result)


def cases():
    top, high = (1 << 31) - 1, (1 << 63) - 1
    # Distinct token and node bases distinguish the two families of indices.
    for kind, flags, integer, aux, left, updated, extra in [
        (1, 0, -1, -1, 9, 6, 6),
        (11, 1 << 42, -1, -1, 9, 6, -1),
        (11, 1 << 41, -1, -1, 13, -1, -1),
        (3, 0, 0, 0, 13, 7, 7),
        (3, 0, -1, -1, 13, -1, -1),
        (13, 0, 2, 1, 13, 2, 8),
        (17, 0, 2, 0, 13, 9, 0),
        (38, 0, -1, -1, 13, -1, -1),
        (38, 0, -1, 1, 13, 6, 1),
    ]:
        node = [integer, flags, kind, -1, 0, 3, -2, 2, 17, -1, top, -3, 5, aux]
        yield node, 7, 11, [updated, flags, kind, -1, 11, 14, -2, left, 28, -1, top, -3, 12, extra]
    plain = [0, 0, 2] + [-1] * 11
    yield plain, -1 << 31, top, plain
    yield plain, top + 1, 0, None
    yield plain, 0, -(1 << 31) - 1, None
    for i in (3, 4, 5, 6, 7, 8, 9, 12):
        node = plain.copy()
        node[i] = top
        yield node, 1, 1, None
    yield [high, 0, 1, *plain[3:]], 1, 0, None
    yield [0, 0, 13, *plain[3:-1], top], 1, 0, None


def exact(book):
    fuel, size, limit = book.fuel, book.nodes, sys.getrecursionlimit()

    def words(node):
        return tuple(v % (1 << (64 if i < 2 else 32)) for i, v in enumerate(node))

    def run(name, guard=False):
        book.fuel, book.nodes = fuel, size
        return outcome(book, args, name, guard=guard)

    yes = book.quote(wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap("True"))))
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for node, tb, nb, wanted in cases():
            args = words(node) + (tb % (1 << 64), nb % (1 << 64))
            allowed = run("Requires_3a_entry")
            assert (allowed == yes) == (wanted is not None), (args, allowed.pretty())
            if wanted is not None:
                expected = book.quote(record(words(wanted)))
                for guard in (False, True):
                    result = run("Capture_3a_tree", guard)
                    assert result == expected, (args, guard, result.pretty(), expected.pretty())
    finally:
        sys.setrecursionlimit(limit)


def malformed(evidence):
    token = ["field", "node", "token"]
    for expression in (["i32.shr", token, -1], ["i32.shr", token, 32], ["i32.shr", token, "token_base"],
                       ["i32.shr", "node_base", 7], ["i32.not", "node_base"], ["i32.and", token, "token_base"]):
        rule = {"function": "parse_rebase_node", "requires": ["defined", expression]}
        try:
            contracts.parse_contracts(json.dumps([rule]).encode(), evidence)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed entry {expression}")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"satisfiable", "total", "compiled", "calls"} <= set(receipt["checks"])
    result_scope(folder, receipt, 64, "Node")
    malformed(json.loads((folder / "capture.json").read_bytes()))
    exact(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_body_uses(folder, 104)
    reject_wasm(folder, receipt, CHANGES, goal="BACKEND.same_code")
