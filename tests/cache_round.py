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
    if receipt["function"] != "cache_sip_round":
        xors = [n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 33]
        assert len(xors) == 2 and len(adds) == 5
        reject_ir(ir, root, [
            (xors[0], "integer", 26), (xors[1], "symbol", 0),
            (nodes[xors[0]["right"]], "type_id", 5), (nodes[xors[1]["left"]], "type_id", 8),
        ])
        if receipt["function"] == "cache_sp_u8":
            reject_wasm(folder, receipt, [("byte marker", "4280027c2108", "4281027c2108")], "begin")
        else:
            reject_wasm(folder, receipt, [("wrong input field", "41186a410810fd17220a", "41106a410810fd17220a")], "prefix")
            reject_wasm(folder, receipt, [("missing counter increment", "42017c2102", "42007c2102")], "finish")
        return
    assert len(adds) == 4
    reject_ir(ir, root, [
        (adds[0], "integer", 33), (adds[-1], "symbol", 0),
        (nodes[adds[0]["right"]], "type_id", 5), (nodes[adds[-1]["left"]], "type_id", 8),
    ])
    reject_wasm(folder, receipt, [("first rotation", "420d86", "420c86")], "first")
    reject_wasm(folder, receipt, [("second pair rotation", "421586", "421686")], "finish")
