"""Check the retained prefix, visit stamps and appended symbols."""
import json
from pathlib import Path
import sys
from types import SimpleNamespace

import proof_loops

from changes import changed_steps, checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from node_origins import source_literals
from stack_scan import table
from step_entries import MINUS_ONE, outcome


EDITS = [
    ("advance the clock by two", "030042017c21", "030042027c21"),
    ("start writing in the second row", "210442002105", "210442012105"),
    ("omit the first row", "210542002106", "210542012106"),
    ("include the next row", "062007590d01", "062007550d01"),
    ("read using the output index", "0d0120062108", "0d0120052108"),
    ("drop narrowed type zero", "00420053047f", "00420057047f"),
    ("keep duplicate rows", "002004510b45", "002004520b45"),
    ("change the sign-extension destination", "aa1f10ff170b21092008", "aa1f10ff170b21092006"),
    ("stamp the index instead of the tag", "210320042109", "210320062109"),
    ("write at the input position", "09a72005a741", "09a72006a741"),
    ("write the input position", "210320082109", "210320062109"),
    ("advance the output by two", "200542017c21", "200542027c21"),
    ("read the symbol by loop index", "092009a72008", "092009a72006"),
    ("skip alternate rows", "200642017c21", "200642027c21"),
    ("publish the original count", "210220052104", "210220072104"),
]


def cases():
    top = (1 << 63) - 1

    def variable(symbol, narrowed, seen):
        return [symbol, 11, 12, 13, 14, narrowed, 16, 17, 18, 19, 20, 21, seen]

    def case(indices, *, count=None, clock=4, head=-1, tail=-1, used=0):
        variables = [variable(41, 5, 0), variable(42, -1, 0), variable(43, 3, 5), variable(44, 9, 2)]
        cells = [[17, 1], [29, -1]]
        counts = len(indices) if count is None else count
        indices = [[i] for i in indices]

        def row_table(xs):
            return atom("Table", table(*xs))

        def record(fields):
            result = atom("EmptyRecord")
            for key, value in fields[::-1]:
                result = atom("Field", key, value, result)
            return result

        def word(x):
            return atom("Word", x & MINUS_ONE)

        def end():
            c = record([(8, row_table(variables)), (55, row_table(cells)), (60, row_table(indices)),
                        (87, word(clock)), (90, word(write))])
            linked = record([(0, word(head)), (1, word(tail)), (2, word(used))])
            return atom("Good", pair(c, linked))
        args = (table(*variables), table(*cells), table(*indices),
                *(n & MINUS_ONE for n in (clock, counts, head, tail, used)))
        # The condition reserves an increment for every possible push.
        # The implementation can still succeed when it skips some rows.
        allowed = clock < top and (counts <= 0 or (
            counts <= len(indices) and all(0 <= i < len(variables) for i, in indices[:counts])
            and used + counts <= top and tail < len(cells)))
        clock += 1
        write = 0
        guarded = True
        fault = atom("Fault")
        if clock > top:
            return args, allowed, fault, fault
        for i in range(counts):
            if i >= len(indices) or not 0 <= indices[i][0] < len(variables):
                return args, allowed, fault, fault
            vi = indices[i][0]
            row = variables[vi]
            if row[5] < 0 or row[12] == clock:
                continue
            row[12] = clock
            indices[write][0] = vi
            write += 1
            j = len(cells)
            guarded = guarded and tail < j
            cells.append([row[0], -1])
            if tail < 0:
                head = j
            elif tail > j:
                return args, allowed, fault, fault
            else:
                cells[tail][1] = j
            tail = j
            used += 1
            if used > top:
                return args, allowed, fault, fault
        return args, allowed, end(), end() if guarded else fault

    for chain in ([], [0], [1], [2], [0, 0], [0, 3], [2, 1, 3, 0, 3, 1], [-1], [3, 4], [4, 1]):
        yield case(chain)
        yield case(chain, head=0, tail=1, used=2)
    yield case([], count=-3, tail=8, used=top)
    yield case([0, 2, 9], count=2)
    yield case([0, 3], count=3)
    yield case([0, 3], used=top-1)
    yield case([0, 1], used=top-1)
    yield case([0, 3], used=top-2)
    yield case([3], head=0, tail=2, used=2)
    yield case([0], head=0, tail=3, used=2)
    yield case([1], head=0, tail=3, used=2)
    yield case([0, 2], clock=top)
    yield case([3, 0], clock=-1)
    yield case([0, 2], clock=top-1)


def entries(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        for j, (args, allowed, result, guarded) in enumerate(cases(), 1):
            required = atom("Good", bit(allowed))
            for name, guard, expected in (("Requires_3a_entry", False, required),
                                          ("Capture_3a_tree", False, result),
                                          ("Capture_3a_tree", True, guarded)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, name, guard=guard)
                want = book.quote(expected)
                assert got == want, (j, name, guard, got.brief(), want.brief())
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", j, "narrowing prefixes, assignments and both returned records")


def agreement(folder, capture):
    source = (folder / "PROOF.bend").read_text()
    assert proof_loops.requests_agreement(capture, source)
    entry, push = capture.evidence["functions"]
    writer = entry["emission"]
    call, = writer["calls"]
    assert call["function"] == 1 and call["kind"] == "whole"

    def accepts(edge, helper):
        caller = {**entry, "emission": {**writer, "calls": [edge]}}
        evidence = {**capture.evidence, "functions": [caller, helper]}
        return proof_loops.requests_agreement(SimpleNamespace(evidence=evidence, known={}), source)

    for index in (0, 2, None, True):
        assert not accepts({**call, "function": index}, push)
    assert not accepts({k: v for k, v in call.items() if k != "function"}, push)
    assert not accepts({**call, "kind": "part"}, push)
    assert not accepts(call, {**push, "loops": entry["loops"]})
    for change in ({"procedure": False}, {"calls": [call]}):
        assert not accepts(call, {**push, "emission": {**push["emission"], **change}})


def source(folder):
    ir, root, capture = checked_rows(folder)
    assert capture.reading == "="
    agreement(folder, capture)
    reject_body_uses(folder, 40)
    source_literals(folder, capture, [
        ("check_logical_capture", b"narrowed: CheckList&) {\n    c.flow_clock += ", b"1", b"2"),
        ("check_logical_capture", b"let tag = c.flow_clock; var write = ", b"0", b"1"),
        ("check_logical_capture", b"c.narrowed_variables[write] = vi; write += ", b"1", b"2"),
        ("check_list_push", b"c.integer_work[list.last].next = id; }\n    list.last = id; list.count += ", b"1", b"2"),
    ])
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19, 22, 36)]
    assert len(edits) == 29
    reject_ir(ir, root, edits)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert "partial" not in record and {"total", "satisfiable", "calls", "execution", "compiled"} <= record["checks"].keys()
    rule = Path(__file__).resolve().parents[1] / "examples/links/checker/conditions.json"
    helper, = json.loads(rule.read_bytes())
    assert record["contracts"]["calls"] == [{"index": 1, **helper}]
    assert json.loads((folder / "contracts.json").read_bytes()) == [record["contracts"]["entry"], helper]
    source(folder)
    entries(ClosedBook((folder / "Proof.bendtt").read_text()))
    changed_steps(folder, record, EDITS, allow_abort=True)
    reject_wasm(folder, record, EDITS, goal="runs*")
