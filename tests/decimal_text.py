"""Check decimal readers against unbounded integers and reject changed source and Wasm bodies."""
import json
import os
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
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
        ], "DecimalMachine.stop", isolated=True)
        reject_wasm(folder, receipt, [
            ("multiplier", "420a7e", "420b7e"),
            ("cursor increment", "42017c2106", "42027c2106"),
            ("lost cursor update", "20063703", "20043703"),
        ], "DecimalMachine.step", isolated=True)
    else:
        reject_wasm(folder, receipt, [
            ("end comparison", "88510541", "88520541"),
            ("failed reader", "0541000b", "0541010b"),
            ("leaked frame", "20042400", "20032400"),
        ], "NumberMachine.stop", isolated=True)
        reject_wasm(folder, receipt, [
            ("starting position", "420021022006", "420121022006"),
        ], isolated=True)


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
    ], "SuffixMachine.begun", isolated=True)
    reject_wasm(folder, receipt, [
        ("kilo letter", "41eb00470d01", "41ec00470d01"),
        ("mega shift", "42142104", "42152104"),
        ("tera letter", "41d400460d00", "41d500460d00"),
    ], "SuffixMachine.split", isolated=True)
    reject_wasm(folder, receipt, [
        ("digit limit", "4212570d01", "4213570d01"),
        ("slice bound", "200542208856", "200542218856"),
    ], "SuffixMachine.entered", isolated=True)
    reject_wasm(folder, receipt, [
        ("range check", "200487570d01", "200487530d01"),
        ("final shift", "200220048621", "200220048721"),
        ("success flag", "210141012107", "210141002107"),
    ], "SuffixMachine.stop", isolated=True)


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
