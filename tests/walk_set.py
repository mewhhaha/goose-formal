"""Check the walk-set entry condition and the answers at probe boundaries."""
import json
import sys

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap


def rows(*items):
    result = wrap("Nil")
    for item in reversed(items):
        result = wrap("Con", item, result)
    return result


def examples():
    # The pair (2,1) hashes to slot 3 in a four-row table.
    hit, old = rows(2, 1, 7), rows(2, 1, 6)
    root, kind = rows(5, 1, 7), rows(2, 4, 7)
    key = 7, 2, 1
    yield rows(), key, True, False
    yield rows(hit), key, True, True
    yield rows(old), key, True, False
    yield rows(hit, old, old, root), key, True, True
    yield rows(kind, root, hit, root), key, True, True
    yield rows(kind, old, hit, root), key, True, False
    # Without a generation change or an exact pair, probing never
    # finishes. Both the entry condition and the source exhaust their
    # loop budget. A mask of 2 also makes a three-row table repeat a slot.
    yield rows(root), key, None, None
    yield rows(kind, root, kind, root), key, None, None
    yield rows(hit, hit, root), key, None, None
    yield rows(hit, root, hit), key, True, True

    # All three conversions are checked, but only on a nonempty table.
    # A bad cast gives a false entry condition and a fault in the source.
    for i in range(3):
        for too_wide in (1 << 31, (1 << 64) - (1 << 31) - 1):
            values = (*key[:i], too_wide, *key[i + 1:])
            yield rows(), values, True, False
            yield rows(hit), values, False, None


def changes(folder):
    ir, root, original = checked_rows(folder)
    # Change the checked operator while retaining its token. Cover both
    # hash products, the shift, the mask and all tests of the probed row.
    other = {21: 22, 22: 21, 23: 21, 37: 38, 38: 37, 44: 43, 49: 51, 51: 49, 52: 53}
    edits, literals = [], []
    for node in ir["nodes"].values():
        value = node["integer"]
        if node["kind"] == 19:
            edits.append((node, "integer", other[value]))
        elif node["kind"] == 12 and value == 29:
            edits.append((node, "integer", value + 1))
        elif node["kind"] == 12 and value < 0:
            # The signed bits still denote a readable u64. Only the source
            # check compares the new magnitude to the original spelling.
            literals.append((node, "integer", value + 1))
    assert (len(edits), len(literals)) == (14, 2)
    assert original.reading == "+"
    reject_ir(ir, root, edits, general=True)
    reject_stale_source(folder, ir, root, original, literals, function="life_walk_hash")


def check(folder):
    changes(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    assert "calls" in record["checks"] and "total" in record["checks"]
    assert record["contracts"]["calls"] == [
        {"index": 1, "function": "life_walk_hash", "requires": ["<=", "mask", (1 << 63) - 1]}]
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    fuel, nodes = book.fuel, book.nodes
    limit = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for index, (table, key, entry, answer) in enumerate(examples(), 1):
            for name, result in (("Requires_3a_entry", entry), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, nodes
                env = book.invoke("Capture_3a_inputs", (table, *key))
                term = book.invoke(name, ())
                got = book.quote(book.invoke("Goose_3a_eval", (term, env, wrap("Semantics_3a_Exact"))))
                expected = "S.Fault{}" if result is None else f"S.Good{{S.Bit{{{result}{{}}}}}}"
                assert got.pretty() == expected, (index, key, name, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", index, "walk-set entries and answers, including full cycles and wraparound")
    reject_wasm(folder, record, [
        ("hash shift", "421d8885", "421c8885"),
        ("generation comparison", "2006460d00", "2006470d00"),
        ("type comparison", "2008470d00", "2008460d00"),
        ("probe step", "200b42017c200c83", "200b42027c200c83"),
    ], goal="BACKEND.runs")
