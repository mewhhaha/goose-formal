"""Check the old flow row, the narrowed list and both calls on the updated record."""
import json
from pathlib import Path
import sys
import tempfile

import diagnostic_sweep
from changes import reached, reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MAX_COUNT, MINUS_ONE, outcome
from trusted import contracts, kernel, reference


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


def linear_cases(name):
    """Keep the original row distinct from the update and the log entry."""
    def case(before=(0, 1, -1), *, facts=None, state=128, revised=None, born=3,
             stamp=4, index=1, names=(53, 19), count=0, allowed=True):
        facts = before if facts is None else facts
        old = variable(before, born, state)
        new = list(old)
        new[1], new[2], new[5] = facts
        if revised is not None:
            new[17:] = revised

        def variables(row):
            return table((67,), row, (31,))

        entries = [(72, 0, 1, 23, 12, 0, 65, 99)]
        indices = [(i,) for i in names]
        current = variables(old), table(*entries), table(*indices), stamp & MINUS_ONE, count
        args = current + (index & MINUS_ONE,)
        a, b, n = facts
        byte, mask, claim, at = (x & MINUS_ONE for x in new[17:])
        if name == "check_flow_set_full":
            args += (wrap(str(bool(a))), wrap(str(bool(b))), n & MINUS_ONE, byte, mask, claim, at)
            if old != new and born < stamp:
                entries.append((index, *before, *old[17:]))
            if allowed and before[2] < 0 <= n:
                indices[count:count + 1] = [(index,)]
                count += 1
            expected = record(variables(new), table(*entries), table(*indices), current[3], count)
        else:
            assert name == "lin_set" and facts == before
            # The key includes the old Boolean fields and narrowing, then
            # the supplied byte and three words in their original order.
            empty = atom("EmptyRecord")
            given = empty
            for value in (atom("Word", at), atom("Word", claim), atom("Word", mask),
                          atom("Int", 8, byte), atom("Word", n & MINUS_ONE),
                          bit(bool(b)), bit(bool(a)), atom("Word", index & MINUS_ONE)):
                given = pair(value, given)
            reply = table((17, 91)), table((21,)), table((31,), (25,), (16,))
            key = pair(record(*current), given)
            args += (byte, mask, claim, at, pair(pair(key, record(*reply, None, 2)), empty))
            expected = record(*reply, current[3], 2)
        return args, allowed, expected

    for bad in (-1, 3, 1 << 63):
        yield case(index=bad, allowed=False)
    for state in (0, 1, 127, 128, 255):
        yield case(state=state, count=MINUS_ONE)
        yield case(state=state, revised=(255 - state, (1 << 32) - 1, -22, 53))
        yield case((1, 0, 8), born=4, state=state, revised=(255 - state, 0, 8, -9))
    for revised in ((128, 0, -22, 53), (128, (1 << 32) - 1, 0, 53), (128, (1 << 32) - 1, -22, -9)):
        yield case(revised=revised, count=9)
    if name == "check_flow_set_full":
        for facts in ((1, 1, -1), (0, 0, -1), (0, 1, -2)):
            yield case(facts=facts, count=9)
        for count in (0, 1, 2):
            yield case(facts=(1, 0, 0), revised=(0, 5, 6, 7), count=count)
            yield case(facts=(0, 1, MAX_COUNT), born=7, count=count)
        for count in (3, MAX_COUNT, MINUS_ONE):
            yield case(facts=(1, 0, 17), count=count, allowed=False)
        yield case((1, 1, -(1 << 63)), facts=(0, 0, 5), names=(), born=-1, stamp=0)
        yield case((1, 1, 0), facts=(0, 1, -2), born=0, stamp=-1, count=MINUS_ONE)
        yield case((1, 0, 3), facts=(0, 1, 4), count=MINUS_ONE)


def examples(book, name):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        samples = linear_cases if name in ("lin_set", "check_flow_set_full") else cases
        for count, (args, allowed, expected) in enumerate(samples(name), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == allowed, (count, good.pretty())
            # A wrapper can be handed an arbitrary reply even when
            # the underlying update has no slot for a new index.
            if allowed or name in ("check_flow_set", "check_flow_set_full"):
                got = outcome(book, args, "Capture_3a_tree")
                want = atom("Good", expected) if allowed else atom("Fault")
                assert got == book.quote(want), (count, got.pretty(), book.quote(want).pretty())
                book.fuel, book.nodes = fuel, size
                assert outcome(book, args, "Capture_3a_tree", guard=True) == got, count
        print("Checked", count, "flow entries and final records for", name)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def signed_bytes(folder, function):
    # The source copies signed bytes as cells, with no arithmetic on
    # their values. Conditions cannot treat one as a 64-bit index.
    capture = json.loads((folder / "capture.json").read_bytes())
    for name in ("variables", "flow_trail"):
        cell = ["cell", ["field", "c", name], "vi", "lin_state"]
        rule = {"function": function, "requires": ["signed<", cell, 0]}
        try:
            contracts.parse_contracts(json.dumps([rule]).encode(), capture)
        except ValueError as error:
            assert "copied signed byte" in str(error), error
        else:
            raise AssertionError(f"accepted a signed byte in a condition on {name}")


def reject_turn(path, proof, goal, code, old, new):
    """Check the turn on its original instructions, then change one operand."""
    deps = reached(proof, [goal])
    terms = {k: v for k, v in proof.items() if k in deps}
    diagnostic_sweep.reject(path, goal, *diagnostic_sweep.substitute(terms, code, old, new))


def full_stages(folder):
    proof = reference.declarations((folder / "Proof.bendtt").read_text())
    prefix = "BACKEND_3a_"
    assert prefix + "ran" in reached(proof, ["Target_3a_execution"])
    used = reached(proof, [prefix + "ran"])
    assert {prefix + name for name in ("same", "from0", "agreed")} <= used
    turns = reached(proof, [prefix + "from0"])
    assert {prefix + f"turn{i}" for i in range(80)} <= turns

    # Repeat four of the byte edits inside the executed pieces. The
    # comparisons read the assignment bit, the birth stamp and the old
    # narrowing. The claim store must use the supplied claim.
    def get(n):
        return f"(.Wasm_3a_Get, ({kernel.nat(n)},"

    changes = [
        (2, 1, "(.Wasm_3a_Get, (BACKEND_3a_k10,", "(.Wasm_3a_Get, (BACKEND_3a_k11,"),
        (3, 3, ".Wasm_3a_LtS64", ".Wasm_3a_LeS64"),
        (4, 6, ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
        (12, 7, get(7), get(8)),
    ]
    with tempfile.TemporaryDirectory() as work:
        for turn, piece, old, new in changes:
            goal, code = prefix + f"turn{turn}", prefix + f"ahead{piece}"
            reject_turn(Path(work) / "Turn.bendtt", proof, goal, code, old, new)
    print("BendTT rejected changes to the flow comparison, trail, narrowing and claim store")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    source = Path(__file__).resolve().parents[1] / "examples"
    if name in ("check_flow_set", "check_flow_set_full"):
        signed_bytes(folder, name)
        callee = "check_narrowed_add"
        path = source / "ready/check-narrowed-add.json"
    else:
        callee = "check_flow_set_full" if name == "lin_set" else "check_flow_set"
        assert receipt["known"] == [callee]
        path = source / f"known/{callee}.json"
    rules = {c["function"]: c["requires"] for c in receipt["contracts"]["calls"]}
    assert rules == {callee: json.loads(path.read_bytes())[0]["requires"]}

    counts = {"check_flow_set": 65, "check_set_assigned": 10, "check_set_narrowed": 13,
              "check_flow_set_full": 97, "lin_set": 17}
    reject_body_uses(folder, counts[name])
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "check_flow_set_full": [
            ("let an index equal the length", "5a044041b138", "56044041b138"),
            ("compare assignment to the new maybe bit", "2d0000200a", "2d0000200b"),
            ("read the old state without sign extension", "2c0000200c", "2d0000200c"),
            ("test the mask one byte early", "0d00200d41830110fd1741df00", "0d00200d41830110fd1741de00"),
            ("test the old location instead of the claim", "0d00200d41830110fd1741e300", "0d00200d41830110fd1741eb00"),
            ("test the old claim instead of the location", "0d00200d41830110fd1741eb00", "0d00200d41830110fd1741e300"),
            ("log a variable born at the stamp", "29030053", "29030057"),
            ("record the mask byte as the state", "2110200d41830110fd1741de00", "2110200d41830110fd1741df00"),
            ("record the mask one byte early", "2110200d41830110fd1741df00", "2110200d41830110fd1741de00"),
            ("log the old location twice", "2110200d41830110fd1741e300", "2110200d41830110fd1741eb00"),
            ("log the old claim twice", "2110200d41830110fd1741eb00", "2110200d41830110fd1741e300"),
            ("copy one fewer byte into the trail", "4127fc0a0000", "4126fc0a0000"),
            ("skip narrowing to zero", "530d00200d", "570d00200d"),
            ("treat a previous zero as absent", "590d002000", "550d002000"),
            ("increment the count twice", "2903004201", "2903004202"),
            ("store the other assignment bit", "200a3a0000", "200b3a0000"),
            ("save the variable index as its narrowing", "20042114", "20012114"),
            ("save the low mask byte as the state", "200c210b", "2006210b"),
            ("store the state as the empty mask", "2006210b", "200c210b"),
            ("store the location as the claim", "20072114", "20082114"),
            ("store the claim as the location", "20082114", "20072114"),
        ],
        "lin_set": [
            ("allow an index equal to the length", "5a044041be38", "56044041be38"),
            ("use a shorter variable stride", "4183016c", "4182016c"),
            ("pass the maybe bit as assigned", "41086a4101", "41096a4101"),
            ("pass the assigned bit as maybe", "10fd174109", "10fd174108"),
            ("read the narrowing one byte late", "10fd17410c", "10fd17410d"),
            ("pass the mask as the state", "20062003", "20032003"),
            ("pass the state as the mask", "20032004", "20062004"),
            ("pass the location as the claim", "20042005", "20052005"),
            ("pass the claim as the location", "200510c705", "200410c705"),
        ],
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
    # The staged setter ties its pieces to the complete function in same.
    # An edited Wasm body fails there, before the final execution theorem.
    goal = "BACKEND.same" if name == "check_flow_set_full" else "BACKEND.ran"
    reject_wasm(folder, receipt, changes[name], goal=goal)
    if name == "check_flow_set_full":
        full_stages(folder)
