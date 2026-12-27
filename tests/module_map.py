"""Check the exact table probes used by life_mod_map_get."""
import json
import sys

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap


def rows(table):
    result = wrap("Nil")
    for item in reversed(table):
        result = wrap("Con", wrap("Con", item % (1 << 32), wrap("Nil")), result)
    return result


def examples():
    # The current generation is 7. A stale tag needs neither the key
    # nor the value. Only a hit needs its corresponding value.
    yield [1], [41], [7], 1, True, 41
    yield [1], [], [6], 1, True, -1
    yield [1], [], [7], 1, False, None
    yield [1], [41], [], 1, False, None
    yield [0, 0], [], [6, 7], 1, True, -1
    yield [0, 0], [], [7], 1, False, None
    # An empty key table is excluded, even for an inconsistent worker
    # with a readable but stale tag at slot zero.
    yield [], [], [], 0, False, None
    yield [], [], [6], 0, False, -1
    yield [], [], [7], 0, False, None

    # Symbol 5 starts at slot 3, then visits slots 0 and 1.
    yield [5, 0, 0, 0], [17], [7, 7, 7, 7], 5, True, 17
    yield [0, 5, 0, 0], [17, -9], [7, 7, 7, 7], 5, True, -9
    yield [5, 0, 0, 0], [], [7, 7, 7, 6], 5, True, -1
    yield [0, 5, 0, 0], [17], [7, 7, 7, 7], 5, False, None
    # The condition and the source exhaust their budgets on a full
    # cycle, or when a non-power-of-two length traps the probe at 0.
    yield [0], [4], [7], 1, None, None
    yield [0, 0, 0, 0], [], [7, 7, 7, 7], 5, None, None
    yield [0, 1, 0], [], [7, 6, 6], 1, None, None
    yield [1, 0, 0], [4], [7, 7, 7], 1, True, 4

    for symbol in (-1, -(1 << 31), (1 << 31) - 1):
        yield [symbol], [-2], [7], symbol, True, -2
    for symbol in (1 << 31, -(1 << 31) - 1):
        yield [0], [], [6], symbol, False, None


def cases(book):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (keys, slots, tags, symbol, entry, answer) in enumerate(examples(), 1):
            condition = fault if entry is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(entry))))
            if answer is None:
                value = fault
            elif answer == -1:
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Limit", wrap("True"), 0))
            else:
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", answer % (1 << 64)))
            for name, expected in (("Requires_3a_entry", condition), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, nodes
                env = book.invoke("Capture_3a_inputs", (rows(keys), rows(slots), rows(tags), 7, symbol % (1 << 64)))
                term = book.invoke(name, ())
                got = book.quote(book.invoke("Goose_3a_eval", (term, env, wrap("Semantics_3a_Exact"))))
                want = book.quote(expected)
                assert got == want, (i, symbol, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, "module probes, including stale tags, wraparound, bad casts and full cycles")


def changes(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    other = {21: 22, 22: 21, 23: 21, 37: 38, 44: 43, 49: 51}
    edits, literals = [], []
    for node in ir["nodes"].values():
        value = node["integer"]
        if node["kind"] == 19:
            edits.append((node, "integer", other[value]))
        elif node["kind"] == 12 and value < 0:
            literals.append((node, "integer", value + 1))
        elif node["kind"] == 12:
            edits.append((node, "integer", value + 1))
    assert (len(edits), len(literals)) == (12, 1)
    reject_ir(ir, root, edits, general=True)
    reject_stale_source(folder, ir, root, original, literals)


def check(folder):
    changes(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    assert "total" in record["checks"]
    cases(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, record, [
        ("hash shift", "7e422088200383", "7e421f88200383"),
        ("stale generation", "200746450d01", "200747450d01"),
        ("key comparison", "200846450d00", "200847450d00"),
        ("signed slot", "280200ac2102", "280200ad2102"),
        ("probe step", "200442017c200383", "200442027c200383"),
    ], goal="BACKEND.runs_loop0_started")
