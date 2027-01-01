"""Check both ways of skipping a variable and the exact rows left by active scans."""
import json
import sys
from pathlib import Path

from changes import changed_steps, reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from flow_entries import variable
from image_owner import atom, bit
from proof_terms import wrap
from stack_scan import table
from step_entries import MINUS_ONE, outcome


def var(i, *, born=3, linear=True, borrow=False, state=1, mask=7, claim=91, narrowed=-1):
    row = variable((i % 2, 1 - i % 2, narrowed), born, state)
    row[0] = 100 + i
    row[14:16] = int(linear), int(borrow)
    row[18:] = mask, claim, 47 + i
    return row


def undo(i, row):
    return i, row[1], row[2], row[5], *row[17:]


def final_record(fields):
    result = atom("EmptyRecord")
    for key, value in reversed(fields):
        result = atom("Field", key, value, result)
    return atom("Good", result)


def scan_cases(name):
    clear = name == "lin_clear_empties"

    def case(rows, active=True, serial=91, stamp=4, count=MINUS_ONE):
        log = [(53, 1, 0, 7, 0, 1, 9, 0)]
        ids = table((12,), (34,))
        args = (table(*rows), table(*log), ids, stamp & MINUS_ONE, count,
                wrap(str(active)) if clear else serial & MINUS_ONE)
        result = []
        for i, original in enumerate(rows):
            row = original.copy()
            if clear:
                hit = active and (row[14] or row[15]) and row[18] != 0
            else:
                hit = row[14] and row[17] == 1 and row[19] == serial
            if hit:
                if row[11] < stamp:
                    log.append(undo(i, row))
                if clear:
                    row[18] = 0
                else:
                    row[17:20] = 2, 0, 0
            result.append(row)
        fields = [(8, atom("Table", table(*result))), (58, atom("Table", table(*log))),
                  (60, atom("Table", ids)), (88, atom("Word", args[3])), (90, atom("Word", count))]
        if clear:
            fields.append((113, bit(active)))
        return args, True, final_record(fields)

    yield case([])
    for state in (0, 1, 2, 127, 128, 255):
        yield case([var(0, state=state)])
    for linear in (False, True):
        for borrow in (False, True):
            for mask in (0, 1, (1 << 32) - 1):
                yield case([var(0, linear=linear, borrow=borrow, mask=mask)])
    for stamp in (-1, 0, 3, 4):
        yield case([var(0, born=-1), var(1, born=3, narrowed=7), var(2, born=4)], stamp=stamp, count=1)
    mixed = [var(0), var(1, linear=False, borrow=True), var(2, mask=0), var(3, linear=False), var(4)]
    yield case(mixed)
    if clear:
        yield case(mixed, active=False)
        yield case([], active=False)
    else:
        for serial in (-1, 0, 91, 1 << 62):
            yield case([var(0, claim=serial), var(1, claim=serial + 1), var(2, claim=serial)], serial=serial)


def logical_cases():
    def case(kills, lookup=(1, 0), *, node=3, stamp=4, narrowed=7, born=3):
        rows = [var(0, narrowed=9, born=4), var(1, narrowed=narrowed, born=born)]
        log = [(53, 0, 1, 2, 0, 1, 9, 0)]
        ids = table((12,), (34,))
        indices = table(*[(i,) for i in lookup])
        pending = table(*kills)
        args = (table(*rows), indices, table(*log), ids, pending, stamp & MINUS_ONE,
                MINUS_ONE, node & MINUS_ONE)
        for key, symbol in kills:
            if key != node or symbol < 0 or symbol >= len(lookup):
                continue
            i = lookup[symbol]
            if i < 0:
                continue
            if i >= len(rows):
                return args, False, atom("Fault")
            row = rows[i]
            if row[5] != -1:
                if row[11] < stamp:
                    log.append(undo(i, row))
                row[5] = -1
        return args, True, final_record([
            (8, atom("Table", table(*rows))), (9, atom("Table", indices)), (58, atom("Table", table(*log))),
            (60, atom("Table", ids)), (77, atom("Table", pending)), (88, atom("Word", args[5])),
            (90, atom("Word", args[6])),
        ])

    yield case([], ())
    yield case([(3, 0)], ())
    for symbol in (-1, 0, 1, 2, 1 << 60):
        yield case([(3, symbol)])
        yield case([(3, symbol)], (91, 87))
    for value in (-(1 << 63), -2, -1, 0, 1, 2, 1 << 62):
        yield case([(3, 0)], (value,))
        yield case([(4, 0)], (value,))
    for narrowed in (-(1 << 63), -2, -1, 0, 1, 9):
        yield case([(3, 0), (3, 0)], narrowed=narrowed)
    for born in (-1, 3, 4, 5):
        yield case([(3, 0), (2, 1), (3, 1)], born=born)
    yield case([(3, 1), (3, 0), (3, 1)], (1, 1))
    yield case([(3, 0), (3, 1)], (1, 91))
    yield case([(2, 0), (3, 1)], (91, 1))
    yield case([(-4, 0), (3, 1), (-4, 1)], node=-4, stamp=5)


def examples(book, name):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 50000))
        samples = logical_cases() if name == "check_logical_apply" else scan_cases(name)
        for count, (args, allowed, expected) in enumerate(samples, 1):
            book.fuel, book.nodes = fuel, size
            test = outcome(book, args, "Requires_3a_entry")
            assert test == book.quote(atom("Good", bit(allowed))), (count, test.brief())
            for guard in (False, True):
                book.fuel, book.nodes = fuel, size
                answer = outcome(book, args, "Capture_3a_tree", guard=guard)
                assert answer == book.quote(expected), (count, guard, answer.brief())
        print("Checked", count, "scan conditions and final records for", name)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    assert not receipt.get("known")
    examples_dir = Path(__file__).resolve().parents[1] / "examples"
    setter = "check_set_narrowed" if name == "check_logical_apply" else "lin_set"
    rules = json.loads((examples_dir / "known" / f"{setter}.json").read_bytes())
    # The setter can omit an inlined callee's own calls. Check its
    # condition and the condition at every subsequent call in the scan.
    entry = {rule["function"]: rule["requires"] for rule in rules}
    entry["check_narrowed_add"] = json.loads((examples_dir / "ready/check-narrowed-add.json").read_bytes())[0]["requires"]
    assert {rule["function"]: rule["requires"] for rule in receipt["contracts"]["calls"]} == entry

    counts = {"lin_clear_empties": 25, "lin_release_scope_claims": 22, "check_logical_apply": 16}
    reject_body_uses(folder, counts[name])
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "lin_clear_empties": [
            ("skip active linear tracking", "0d000c01", "0d010c01"),
            ("visit a row past the limit", "590d012001", "550d012001"),
            ("test only borrowing", "41d4006a", "41d5006a"),
            ("ignore borrowing", "41d5006a", "41d4006a"),
            ("compare the mask to one", "2802004100", "2802004101"),
            ("copy the mask byte into the state", "41de006a", "41df006a"),
            ("copy the location as the claim", "41e3006a", "41eb006a"),
            ("copy the claim as the location", "41eb006a", "41e3006a"),
            ("pass the maybe bit as assigned", "41086a4101", "41096a4101"),
            ("pass the assigned bit as maybe", "10fd174109", "10fd174108"),
            ("read the narrowing one byte late", "10fd17410c", "10fd17410d"),
            ("leave the first bit set", "41002004", "41012004"),
            ("skip every other row", "20014201", "20014202"),
        ],
        "lin_release_scope_claims": [
            ("step over the stopping index", "590d012002", "550d012002"),
            ("trap at a valid row instead of a missing one", "5a044041f73c", "54044041f73c"),
            ("look at borrowing instead of ownership", "41d4006a", "41d5006a"),
            ("release consumed rows instead of claimed rows", "2c00004101", "2c00004102"),
            ("compare the location against the serial", "41e3006a", "41eb006a"),
            ("skip the matching scope", "520d002000", "510d002000"),
            ("pass the claim as the location", "41eb006a", "41e3006a"),
            ("copy the maybe bit as assigned", "41086a4101", "41096a4101"),
            ("copy the assigned bit as maybe", "10fd174109", "10fd174108"),
            ("read the narrowing one byte late", "10fd17410c", "10fd17410d"),
            ("leave the state claimed", "41024100", "41014100"),
            ("leave the first bit set", "41004200", "41014200"),
            ("write a nonzero claim", "42002005", "42012005"),
            ("advance by two", "20024201", "20024202"),
        ],
        "check_logical_apply": [
            ("exit at a valid kill", "5a0d012009", "580d012009"),
            ("skip matching nodes", "510d00200b", "520d00200b"),
            ("use the node instead of the symbol", "41086a4108", "41006a4108"),
            ("skip symbol zero", "53047f4101", "57047f4101"),
            ("allow lookup at the length", "42208859", "42208855"),
            ("use variable zero for a missing lookup", "427f2102", "42002102"),
            ("halve the lookup stride", "4103746a", "4102746a"),
            ("skip the first variable", "530d002000", "570d002000"),
            ("trap at a valid variable index", "5a044041c538", "54044041c538"),
            ("compute the assigned bit with a shorter stride", "4183016c6a41830110fd174108", "4182016c6a41830110fd174108"),
            ("pass the maybe bit twice", "41086a4101", "41096a4101"),
            ("pass the assigned bit twice", "10fd174109", "10fd174108"),
            ("narrow to zero", "427f10c605", "420010c605"),
            ("skip every other kill", "20044201", "20044202"),
        ],
    }
    changed_steps(folder, receipt, changes[name], allow_abort=True)
    reject_wasm(folder, receipt, changes[name], goal="runs*")
