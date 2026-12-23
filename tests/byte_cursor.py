"""Check the i64 cursor readers against memory and reject changed source and Wasm bodies."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


NAMES = ("cache_get_u8", "cache_get_u32", "cache_get_i32", "cache_get_u64")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    step, = [n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 26]
    cell = nodes[step["left"]]
    reference = ir["types"][cell["type_id"]]
    # A shared or resized reference is not an exclusive eight-byte cell.
    changes = [
        (step, "integer", 33), (step, "type_id", 5), (nodes[step["right"]], "type_id", 8),
        (cell, "type_id", 5), (reference, "flags", 1), (reference, "size", 8), (reference, "element", 9),
    ]
    if name != "cache_get_u8":
        ors = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 50]
        shifts = [nodes[n["right"]] for n in ors]
        changes += [(nodes[shift["right"]], "integer", 12) for shift in shifts]
        changes += [(shifts[0], "integer", 44), (nodes[shifts[0]["left"]], "flags", 512)]
        # A caller must pass its own cursor, not another word or a cast of it.
        calls = [n for n in nodes.values() if n["kind"] == 20 and ir["symbols"][n["symbol"]]["node"] >= 0]
        for call in calls:
            data = nodes[call["first"]]
            passed = nodes[data["next"]]
            changes += [(passed, "symbol", data["symbol"]), (passed, "coerced_type", 9)]
        assert len(calls) == {"cache_get_u32": 0, "cache_get_i32": 1, "cache_get_u64": 2}[name]
    reject_ir(ir, root, changes)
    if name == "cache_get_u8":
        reject_wasm(folder, receipt, [
            ("cursor increment", "42017c2104", "42027c2104"),
            ("lost cursor update", "42017c2104", "42007c2104"),
            ("cursor field offset", "290300200042", "290308200042"),
            ("wrong stored word", "2004370300", "2003370300"),
        ])
    elif name == "cache_get_u32":
        reject_wasm(folder, receipt, [
            ("cursor increment", "42047c2106", "42037c2106"),
            ("second byte offset", "42017c2207", "42027c2207"),
            ("byte order", "4208a774", "4210a774"),
        ], isolated=True)
