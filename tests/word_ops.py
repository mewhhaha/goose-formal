"""Recheck low-level word operations against altered checked inputs and actual compiler bytes."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm

CASES = {
    "life_assume_meta": [
        ("frame shift", "420686", "420586"),
        ("flag mask", "42042107", "42082107"),
        ("overlapping state", "200384a7", "200385a7"),
        ("sign vs logical", "420386", "420387"),
    ],
}


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    if name == "life_assume_meta":
        shifts = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 43]
        assert len(shifts) == 2
        shift = shifts[0]
        amount = nodes[shift["right"]]
        cast, = [n for n in nodes.values() if n["kind"] == 45]
        reject_ir(ir, root, [
            (shift, "integer", 44), (shift, "aux", 9),
            (amount, "type_id", 9), (amount, "integer", 64),
            (cast, "type_id", 8),
        ])
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    reject_wasm(folder, record, CASES[name])
