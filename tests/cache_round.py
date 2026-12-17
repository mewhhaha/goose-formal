"""Check both sides of the staged record update against the linked instructions."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    adds = [n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 26]
    assert len(adds) == 4
    reject_ir(ir, root, [
        (adds[0], "integer", 33), (adds[-1], "symbol", 0),
        (nodes[adds[0]["right"]], "type_id", 5), (nodes[adds[-1]["left"]], "type_id", 8),
    ])
    reject_wasm(folder, receipt, [("first rotation", "420d86", "420c86")], "first")
    reject_wasm(folder, receipt, [("second pair rotation", "421586", "421686")], "finish")
