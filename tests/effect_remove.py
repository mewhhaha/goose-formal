"""Check the first stopping slot and both invalidated effect caches."""
import json
import sys

from changes import reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap


def rows(table):
    result = wrap("Nil")
    for item in reversed(table):
        result = wrap("Con", wrap("Con", item, wrap("Nil")), result)
    return result


def examples():
    # Key 1 starts at slot 3 in a four-row table. An empty slot
    # stops the probe even if the key occurs later.
    key = 0, 0, 0
    yield [], key, False, None
    yield [0], key, True, None
    yield [1], key, True, 0
    yield [1, 0, 2, 1], key, True, 3
    yield [1, 15, 2, 15], key, True, 0
    yield [0, 1, 2, 15], key, True, None
    yield [15, 2, 1, 2], key, True, 2
    # The source and condition both run out of steps on a cycle.
    # With a mask of 2 the probe repeats slot 2 despite an empty row.
    yield [2], key, None, None
    yield [15, 2, 2, 15], key, None, None
    yield [0, 1, 2], key, None, None
    yield [2, 2, 1], key, True, 2
    high = 1 << 63
    yield [high + 1], (1 << 29, 0, 0), True, 0
    yield [1], (1 << 30, 0, 0), True, 0
    yield [17], (0, 1, 0), True, 0
    yield [15], (0, 0, 14), True, 0
    yield [0], (0, 0, 2 * high - 1), True, None
    yield [1], (high, 0, 0), False, None
    yield [1], (0, high, 0), False, None
    yield [1], (0, 0, high - 1), False, None


def result(table, index):
    values = list(table)
    if index is None:
        first, second = (wrap("Semantics_3a_Word", n) for n in (29, 37))
    else:
        values[index] = 15
        first = second = wrap("Semantics_3a_Limit", wrap("True"), 0)
    record = wrap("Semantics_3a_EmptyRecord")
    for slot, value in ((132, second), (129, first), (15, wrap("Semantics_3a_Table", rows(values)))):
        record = wrap("Semantics_3a_Field", slot, value, record)
    return wrap("Semantics_3a_Good", record)


def cases(book):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (table, key, entry, hit) in enumerate(examples(), 1):
            condition = fault if entry is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(entry))))
            for name, expected in (("Requires_3a_entry", condition),
                                   ("Capture_3a_tree", result(table, hit) if entry else fault)):
                book.fuel, book.nodes = fuel, nodes
                env = book.invoke("Capture_3a_inputs", (rows(table), 29, 37, *key))
                term = book.invoke(name, ())
                got = book.quote(book.invoke("Goose_3a_eval", (term, env, wrap("Semantics_3a_Exact"))))
                want = book.quote(expected)
                assert got == want, (i, key, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, "effect entries and answers, including cycles, tombstones and wraparound")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert "calls" in record["checks"] and "total" in record["checks"]
    assert [(r["index"], r["function"]) for r in record["contracts"]["calls"]] == [
        (1, "check_effect_key"), (2, "check_effect_slot")]
    cases(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, record, [
        ("function shift", "2006422286", "2006422186"),
        ("hash shift", "2007421f8885", "2007421e8885"),
        ("tombstone", "420f21072009", "420e21072009"),
        ("second invalidation", "41d0106a4108", "41b8106a4108"),
        ("probe step", "200542017c200683", "200542027c200683"),
    ], goal="BACKEND.runs_loop0_started")
