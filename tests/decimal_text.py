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
