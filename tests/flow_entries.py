"""Check the old flow row, the narrowed list and both calls on the updated record."""
import json
from pathlib import Path
import sys

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MAX_COUNT, MINUS_ONE, outcome
from trusted import contracts


def record(variables, trail, narrowed, stamp, count):
    result = atom("Field", 90, atom("Word", count), atom("EmptyRecord"))
    if stamp is not None:
        result = atom("Field", 88, atom("Word", stamp), result)
    for field, rows in ((60, narrowed), (58, trail), (8, variables)):
        result = atom("Field", field, atom("Table", rows), result)
    return result


def variable(facts, born, state):
    row = list(range(10, 31))
    row[1], row[2], row[5] = facts
    row[11] = born
    row[17:] = state, (1 << 32) - 1, -22, 53
    return row


def cases(name):
    def case(before, after, *, state=-128, born=3, stamp=4, index=1,
             count=0, log=False, names=(53, 19), written=None, allowed=True):
        # The neighbours, old log and spare slot must survive.
        def variables(facts):
            return table((67,), variable(facts, born, state), (31,))

        entries = [(72, 0, 1, 23, 12, 0, 65, 99)]

        def indices(data):
            return table(*[(i,) for i in data])

        current = variables(before), table(*entries), indices(names), stamp & MINUS_ONE, count
        args = current + (index & MINUS_ONE,)
        a, b, n = after
        flags = wrap(str(bool(a))), wrap(str(bool(b)))
        if name == "check_flow_set":
            args += (*flags, n & MINUS_ONE)
            if log:
                entries.append((index, *before, state, (1 << 32) - 1, -22, 53))
            if written is not None:
                count += 1
                names = written
            expected = record(variables(after), table(*entries), indices(names), current[3], count)
        else:
            # Require all five request fields and the two old flags or
            # old narrowing, respectively. All four reply fields change.
            if name == "check_set_assigned":
                assert n == before[2]
                args += flags
            else:
                assert after[:2] == before[:2]
                args += (n & MINUS_ONE,)
            empty = atom("EmptyRecord")
            given = pair(atom("Word", index & MINUS_ONE), pair(bit(bool(a)),
                         pair(bit(bool(b)), pair(atom("Word", n & MINUS_ONE), empty))))
            key = pair(record(*current), given)
            reply = table((17, 91)), table((21,)), indices((31, 25, 16))
            args += (pair(pair(key, record(*reply, None, 2)), empty),)
            expected = record(*reply, current[3], 2)
        return args, allowed, expected

    start = (0, 1, -1)
    for i in (-1, 3, 1 << 63):
        yield case(start, start, index=i, allowed=False)
    for value in (0, 1, 2, MAX_COUNT, MINUS_ONE):
        yield case(start, start, count=value)
    if name != "check_set_narrowed":
        for flags in ((1, 1), (0, 0), (1, 0)):
            yield case(start, (*flags, -1), count=MINUS_ONE, log=True)
            yield case(start, (*flags, -1), born=4, state=127)
            yield case((1, 0, 8), (*flags, 8), born=6)
    if name != "check_set_assigned":
        for count, values in ((0, (1, 19)), (1, (53, 1)), (2, (53, 19, 1))):
            yield case(start, (0, 1, 0), count=count, written=values, log=True)
        for count in (3, MAX_COUNT, MINUS_ONE):
            yield case(start, (0, 1, 17), count=count, allowed=False)
        yield case(start, (0, 1, MAX_COUNT), names=(), written=(1,), born=7)
        yield case(start, (0, 1, -2), count=9, born=-1, stamp=0, log=True)
        yield case((1, 0, 6), (1, 0, -1), count=9, stamp=-1)
        yield case((1, 1, 6), (1, 1, 8), count=9, log=True, state=127)
    if name == "check_flow_set":
        yield case(start, (1, 0, 5), born=-1, stamp=0, state=-1, log=True, written=(1, 19))
        yield case((1, 0, -(1 << 63)), (0, 1, 2), born=5, state=0, written=(1, 19))


def examples(book, name):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        for count, (args, allowed, expected) in enumerate(cases(name), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == allowed, (count, good.pretty())
            # A wrapper can be handed an arbitrary reply even when
            # the underlying update has no slot for a new index.
            if allowed or name == "check_flow_set":
                got = outcome(book, args, "Capture_3a_tree")
                want = atom("Good", expected) if allowed else atom("Fault")
                assert got == book.quote(want), (count, got.pretty(), book.quote(want).pretty())
        print("Checked", count, "flow entries and final records for", name)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def signed_bytes(folder):
    # The source copies signed bytes as cells, with no arithmetic on
    # their values. Conditions cannot treat one as a 64-bit index.
    capture = json.loads((folder / "capture.json").read_bytes())
    for name in ("variables", "flow_trail"):
        cell = ["cell", ["field", "c", name], "vi", "lin_state"]
        rule = {"function": "check_flow_set", "requires": ["signed<", cell, 0]}
        try:
            contracts.parse_contracts(json.dumps([rule]).encode(), capture)
        except ValueError as error:
            assert "copied signed byte" in str(error), error
        else:
            raise AssertionError(f"accepted a signed byte in a condition on {name}")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    source = Path(__file__).resolve().parents[1] / "examples"
    if name == "check_flow_set":
        signed_bytes(folder)
        callee = "check_narrowed_add"
        path = source / "ready/check-narrowed-add.json"
    else:
        assert receipt["known"] == ["check_flow_set"]
        callee = "check_flow_set"
        path = source / "known/check_flow_set.json"
    rules = {c["function"]: c["requires"] for c in receipt["contracts"]["calls"]}
    assert rules == {callee: json.loads(path.read_bytes())[0]["requires"]}

    reject_body_uses(folder, {"check_flow_set": 65, "check_set_assigned": 10, "check_set_narrowed": 13}[name])
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "check_flow_set": [
            ("compare the old assignment against the maybe bit", "2d00002006470d00", "2d00002007470d00"),
            ("log births at the current stamp", "29030053450d00", "29030057450d00"),
            ("save the old maybe bit as assigned", "210b200841830110fd1741086a4101", "210b200841830110fd1741096a4101"),
            ("read the following byte as the old linear state", "41de006a410110fd17", "41df006a410110fd17"),
            ("move the empty mask to the state byte", "200a41136a210b", "200a41126a210b"),
            ("record the old location as the claim", "41e3006a410810fd17", "41eb006a410810fd17"),
            ("copy a short undo row", "4127fc0a0000", "4126fc0a0000"),
            ("skip narrowing to zero", "20044200530d00", "20044200570d00"),
            ("treat a previous zero as absent", "2903004200590d00", "2903004200550d00"),
            ("overwrite at the end of the list", "0b42208851450d00", "0b42208852450d00"),
            ("reuse a four-byte slot", "2010a72011a74103746a2109", "2010a72011a74102746a2109"),
            ("increment the count twice", "29030042017c210f", "29030042027c210f"),
            ("store the other assignment bit", "21082008410110fd1720063a0000", "21082008410110fd1720073a0000"),
            ("store the new index instead of the narrowing", "21062004210f20064108", "21062001210f20064108"),
        ],
        "check_set_assigned": [
            ("pass the same flag twice", "2000200120042005", "2000200120042004"),
            ("use a different variable stride", "a74183016c6a", "a74182016c6a"),
            ("read the field after the narrowing", "410c6a410810fd17", "410d6a410810fd17"),
            ("accept an index equal to the length", "4220885a0440", "422088560440"),
        ],
        "check_set_narrowed": [
            ("pass the old maybe bit for assigned", "41086a410110fd17", "41096a410110fd17"),
            ("pass the old assigned bit for maybe", "41096a410110fd17", "41086a410110fd17"),
            ("pass the index as narrowing", "200210c605", "200110c605"),
            ("accept an index equal to the length", "4220885a0440", "422088560440"),
        ],
    }
    reject_wasm(folder, receipt, changes[name], goal="BACKEND.ran")
