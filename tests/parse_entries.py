"""Check parser lookahead, the token returned to the caller and every cursor field."""
import json
from pathlib import Path
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def examples(book, name):
    invalid, gt, high = 255, 40, (1 << 63) - 1
    # (position, exclusive end, kinds, expected position and kind).
    # A missing row matters only if refresh actually visits it.
    refresh = [
        (0, 0, (), (0, 0)),
        (3, 1, (), (3, 0)),
        (-1, -1, (), (-1, 0)),
        (high, high, (), (high, 0)),
        (-1, 1, (4,), None),
        (0, 1, (), None),
        (0, 3, (invalid,), None),
        (0, 1, (invalid, 2), (0, invalid)),
        (0, 2, (invalid, invalid, 3), (1, invalid)),
        (0, 3, (invalid, invalid, 3), (2, 3)),
        (1, 5, (3, 7), (1, 7)),
    ]
    advance = [
        (0, 0, (), (0, 0)),
        (0, 1, (), None),
        (0, 1, (5, 6), (0, 5)),
        (0, 1, (invalid, 6), (0, invalid)),
        (0, 2, (5,), None),
        (0, 2, (5, 6), (1, 6)),
        (0, 2, (5, invalid, 6), (1, invalid)),
        (0, 3, (5, invalid), None),
        (0, 4, (5, invalid, invalid, 6), (3, 6)),
        (1, high, (2, 3, 4), (2, 4)),
        (-1, 1, (7,), (0, 7)),
        (-2, 0, (), None),
        (high, high, (), None),
    ]

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    def word(n):
        return atom("Word", n % (1 << 64))

    def bit(b):
        return atom("Bit", wrap(str(b)))

    fuel, nodes, limit = book.fuel, book.nodes, sys.getrecursionlimit()
    count = 0

    def test(position, end, kinds, result, half=False, ask=None):
        nonlocal count
        count += 1
        # The observed token column is at ordinal 7.
        tokens = table(*[(1, 2, 3, 4, 5, 6, 7, k) for k in kinds])
        args = [position % (1 << 64), end % (1 << 64), tokens, 19]
        if name != "parse_refresh":
            args.append(wrap(str(half)))
        if ask is not None:
            args.append(ask)
        match = ask is None or ask == (gt if half else 19)
        if not match:
            result = position, 19
        permitted = atom("Good", bit(result is not None))
        answer = atom("Fault")
        if result is not None:
            new_position, kind = result
            record = atom("EmptyRecord")
            if name != "parse_refresh":
                record = atom("Field", 9, bit(half and not match), record)
            record = atom("Field", 4, word(kind), record)
            record = atom("Field", 3, atom("Table", tokens), record)
            record = atom("Field", 2, word(end), record)
            record = atom("Field", 1, word(new_position), record)
            if name != "parse_refresh":
                value = word(position) if ask is None else bit(match)
                record = atom("Pair", value, record)
            answer = atom("Good", record)
        for fn, want in (("Requires_3a_entry", permitted), ("Capture_3a_tree", answer)):
            book.fuel, book.nodes = fuel, nodes
            actual = outcome(book, args, fn)
            assert actual == book.quote(want), (name, count, fn, actual.pretty(), book.quote(want).pretty())

    try:
        sys.setrecursionlimit(max(limit, 20000))
        if name == "parse_refresh":
            for case in refresh:
                test(*case)
        elif name == "parse_next":
            for case in advance:
                test(*case, True)
        else:
            assert name == "parse_accept"
            # A mismatch never advances, even if the addition would
            # overflow or the token needed for a match is absent.
            for case in advance:
                for half in (False, True):
                    for ask in (19, gt):
                        test(*case, half, ask)
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "entries and cursor results for", name)

def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    expected = {"parse_refresh": set(), "parse_next": {"parse_refresh"},
                "parse_accept": {"parse_next", "parse_refresh"}}[name]
    rules = receipt["contracts"]["calls"]
    assert {rule["function"] for rule in rules} == expected
    assert ("calls" in receipt["checks"]) == bool(expected)
    # This includes the nested refresh reached through parse_next.
    for rule in rules:
        path = Path(__file__).resolve().parents[1] / "examples" / "loops" / (rule["function"] + ".json")
        entry = next(r for r in json.loads(path.read_bytes()) if r["function"] == rule["function"])
        assert rule["requires"] == entry["requires"]
    ir, root, original = checked_rows(folder)
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == {"parse_refresh": 8, "parse_next": 12, "parse_accept": 14}[name]
    reject_ir(ir, root, edits)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "parse_refresh": [
            ("read the row at the end", "20032001590d00", "20032001550d00"),
            ("skip kind 254", "ad42ff01520d01", "ad42fe01520d01"),
            ("advance by two", "42017c2203", "42027c2203"),
        ],
        "parse_next": [
            ("leave a half angle", "410021072006", "410121072006"),
            ("skip a valid token", "42017c2103", "42027c2103"),
            ("skip refresh for invalid", "ad42ff01520d00", "ad42ff01510d00"),
        ],
        "parse_accept": [
            ("use a different angle token", "42282107", "42292107"),
            ("advance on mismatch", "20072001510d00", "20072001520d00"),
            ("leave a half angle", "410021052004", "410121052004"),
        ],
    }
    reject_wasm(folder, receipt, changes[name], goal="BACKEND.runs")
