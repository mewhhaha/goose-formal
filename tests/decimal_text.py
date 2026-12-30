"""Check decimal readers against unbounded integers and reject changed source and Wasm bodies."""
import json
import os
from pathlib import Path
import subprocess
import sys

from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from loop_cases import seq
from proof_terms import wrap
from step_entries import outcome


def helper_ids():
    # Range checks that can be decided without a load, including negatives.
    cap = 1 << 59
    for start, end in [(0, 0), (1, 0), (-1, -1), (0, -1), (1 << 32, 0)]:
        yield b"", start, end, cap, True, -1
    for start, end in [(-1, 0), (1, 2), (1 << 32, 1 << 33), (0, 2)]:
        yield b"9", start, end, 100, False, None
    yield b".", 0, 2, 100, False, -1
    yield b"4:", 0, 4, 25, False, 4
    for c in b"09/.:_aAzZ\0\xff":
        yield bytes([c]), 0, 1, 100, True, c - 48 if 48 <= c <= 57 else -1
    for c in b"_aAzZ":
        yield bytes([55, c]), 0, 2, 8, True, -1
        yield bytes([55, c]), 0, 1, 8, True, 7
    for c in b"+/:[@\\\x60{\0\xff":
        yield bytes([55, c]), 0, 2, 8, True, 7
    # The accumulator has its own bound. A single byte can encode nine.
    for text, value in [(b"9", 9), (b"19", 19), (b"102", 102), (b"00017", 17)]:
        for limit in [value - 1, value, value + 1, cap - 1, cap]:
            yield b"!" + text + b".", 1, len(text) + 2, limit, limit < cap, value if value < limit else -1
    for limit in [0, -1, -(1 << 63), 9, 10, 99]:
        yield b"9928:", 0, 5, limit, True, -1


def id_result(value):
    if value is None:
        return wrap("Semantics_3a_Fault")
    if type(value) is bool:
        atom = wrap("Semantics_3a_Bit", wrap(str(value)))
    elif value == -1:
        atom = wrap("Semantics_3a_Limit", wrap("True"), 0)
    else:
        atom = wrap("Semantics_3a_Word", value)
    return wrap("Semantics_3a_Good", atom)


def check_ids(book):
    limit = sys.getrecursionlimit()
    fuel, size = book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (text, start, end, cap, allowed, expected) in enumerate(helper_ids(), 1):
            args = seq(list(text)), start % (1 << 64), end % (1 << 64), cap % (1 << 64)
            for entry, wanted in (("Requires_3a_entry", allowed), ("Capture_3a_tree", expected),
                                  ("Model_3a_run", expected)):
                book.fuel, book.nodes = fuel, size
                answer = book.quote(book.invoke(entry, args)) if entry == "Model_3a_run" else outcome(book, args, entry)
                assert answer == book.quote(id_result(wanted)), (i, entry, answer.pretty(), wanted)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", i, "entries, model and source results for cc_parse_helper_id")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if name == "cc_parse_helper_id":
        assert "partial" not in receipt and {"total", "satisfiable", "execution"} <= receipt["checks"].keys()
        reject_body_uses(folder, 29)
        check_ids(ClosedBook((folder / "Proof.bendtt").read_text()))
        edits = [
            ("unsigned entry range", "590d002001", "5a0d002001"),
            ("reversed first load bound", "590d00200120004220885a", "590d002001200042208858"),
            ("refuse initial zero", "4130490d00", "4131490d00"),
            ("refuse initial nine", "41394d0d01", "41384d0d01"),
            ("return zero for missing digits", "4d0d010b427f", "4d0d010b4200"),
            ("initialize to one", "42002105", "42012105"),
            ("start at the end", "20012106", "20022106"),
            ("reverse scan stop", "590d0120062007", "550d0120062007"),
            ("reverse scan load bound", "590d01200620075a", "590d012006200756"),
            ("skip zero in a run", "4130490d01", "4131490d01"),
            ("skip nine in a run", "41394b0d01", "41384b0d01"),
            ("reverse the accumulation test", "590d002005", "550d002005"),
            ("wrong radix", "2005420a", "2005420b"),
            ("reverse digit load bound", "5a044041820e", "56044041820e"),
            ("wrong digit base", "41306b41ff01", "41316b41ff01"),
            ("subtract the digit", "7c21050b", "7d21050b"),
            ("skip a byte", "20064201", "20064202"),
            ("reject small results", "590d002006", "550d002006"),
            ("look beyond the endpoint", "590d0120062000", "550d0120062000"),
            ("reverse suffix load bound", "5a044041850e", "56044041850e"),
            ("allow an underscore suffix", "41df0046", "41de0046"),
            ("allow a lowercase a suffix", "41e1004f", "41e2004f"),
            ("allow a capital Z suffix", "41da004d", "41d9004d"),
            ("return zero for a rejected result", "450d010b427f", "450d010b4200"),
            ("return the cursor", "20052104", "20062104"),
        ]
        reject_wasm(folder, receipt, edits, goal="BACKEND.runs")
        return
    if name == "driver_size":
        check_size(folder, receipt)
        return
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = [n for n in nodes.values() if n["kind"] == 28]
    test = nodes[loop["left"]]
    bound = nodes[nodes[test["left"]]["left"]]
    body = nodes[loop["right"]]
    # The trips are limited by the text that the cursor walks over. The loop
    # must fall through to the statement after it, with no other exit.
    changes = [
        (loop, "next", -1), (loop, "third", loop["left"]), (loop, "type_id", 5), (loop, "coerced_type", 5),
        (test, "integer", 53), (bound, "integer", 40), (nodes[bound["right"]], "symbol", loop["symbol"]),
        (body, "type_id", 5), (nodes[body["first"]], "flags", 257),
    ]
    if name == "driver_number":
        check_lending()
        call, = [n for n in nodes.values() if n["kind"] == 20 and ir["symbols"][n["symbol"]]["node"] >= 0]
        text = nodes[call["first"]]
        lent = nodes[text["next"]]
        local = nodes[lent["left"]]
        cell = ir["types"][lent["type_id"]]
        # Only the address of a mutable i64 local may be lent, exclusively.
        changes += [
            (lent, "integer", 23), (lent, "kind", 17), (lent, "type_id", 5), (lent, "coerced_type", 5),
            (local, "symbol", text["symbol"]), (local, "type_id", 9), (local, "coerced_type", 5),
            (nodes[ir["symbols"][local["symbol"]]["node"]], "flags", 256),
            (cell, "flags", 1), (cell, "size", 8), (cell, "element", 9), (text, "symbol", local["symbol"]),
        ]
    reject_ir(ir, root, changes)
    if name == "cache_parse_uint":
        reject_wasm(folder, receipt, [
            ("unsigned position bound", "2005590d01", "20055a0d01"),
            ("first digit", "4130490d", "4131490d"),
            ("last digit", "41394b0d", "413a4b0d"),
            ("digit value", "41306b", "41316b"),
            ("overflow guard", "570d00", "530d00"),
            ("empty text", "2003520d", "2004520d"),
        ], "DecimalMachine.stop")
        reject_wasm(folder, receipt, [
            ("multiplier", "420a7e", "420b7e"),
            ("cursor increment", "42017c2106", "42027c2106"),
            ("lost cursor update", "20063703", "20043703"),
        ], "DecimalMachine.step")
    else:
        reject_wasm(folder, receipt, [
            ("end comparison", "88510541", "88520541"),
            ("failed reader", "0541000b", "0541010b"),
            ("leaked frame", "20042400", "20032400"),
        ], "NumberMachine.stop")
        reject_wasm(folder, receipt, [
            ("starting position", "420021022006", "420121022006"),
        ])


def check_size(folder, receipt):
    """The sized reader passes a checked subslice to driver_number and unpacks both results."""
    ir, root, _ = checked_rows(folder)
    nodes, symbols = ir["nodes"], ir["symbols"]
    calls = [n for n in nodes.values() if n["kind"] == 20 and symbols[n["symbol"]]["node"] >= 0]
    call, = [n for n in calls if nodes[n["first"]]["kind"] == 23]
    binding, = [n for n in nodes.values() if n["kind"] == 10 and n["right"] == call["id"]]
    first = nodes[binding["first"]]
    second = nodes[first["next"]]
    text = nodes[call["first"]]
    reject_ir(ir, root, [
        (binding, "first", second["id"]), (binding, "flags", 256),
        (first, "next", -1), (first, "type_id", 1), (first, "symbol", second["symbol"]),
        (second, "type_id", 5), (second, "symbol", first["symbol"]), (second, "next", first["id"]),
        (call, "type_id", 5), (text, "type_id", 5), (text, "third", text["left"]),
        (nodes[text["left"]], "symbol", nodes[text["third"]]["symbol"]),
    ])
    reject_wasm(folder, receipt, [
        ("ignored letter", "41c200460d00", "41c300460d00"),
        ("empty text", "2003420057", "2003420157"),
    ], "SuffixMachine.begun")
    reject_wasm(folder, receipt, [
        ("kilo letter", "41eb00470d01", "41ec00470d01"),
        ("mega shift", "42142104", "42152104"),
        ("tera letter", "41d400460d00", "41d500460d00"),
    ], "SuffixMachine.split")
    reject_wasm(folder, receipt, [
        ("digit limit", "4212570d01", "4213570d01"),
        ("slice bound", "200542208856", "200542218856"),
    ], "SuffixMachine.entered")
    reject_wasm(folder, receipt, [
        ("range check", "200487570d01", "200487530d01"),
        ("final shift", "200220048621", "200220048721"),
        ("success flag", "210141012107", "210141002107"),
    ], "SuffixMachine.stop")


def check_lending():
    """Both extractors accept a lent local only where a binding unpacks its last value."""
    from tools import extractor
    from trusted.capture import capture

    source = Path(__file__).with_name("lent.goose")
    data = subprocess.run([os.environ["GOOSEW"], "--library", "--check", "--dump-ir", source],
                          stdout=subprocess.PIPE, check=True).stdout
    ir = json.loads(data)
    extract = extractor.command(len(data))
    subprocess.run([*extract, "lent"], input=data, stdout=subprocess.PIPE, check=True)
    capture(ir, "lent")
    names = ["returned", "pair_returned", "second_returned", "nested"]
    for name in names:
        run = subprocess.run([*extract, name], input=data, capture_output=True)
        if run.returncode == 0 or not run.stderr.startswith(b"gooxedo: line "):
            raise AssertionError(f"unexpected extraction of {name}: {run.stderr!r}")
        try:
            capture(ir, name)
        except ValueError:
            continue
        raise AssertionError(f"captured a leaked position in {name}")
    print("Both extractors rejected", len(names), "leaked positions")
