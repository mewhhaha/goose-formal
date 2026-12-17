"""Exercise the actual bounds, type reads and four scalar calls."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def rows(folder):
    ir, root, capture = checked_rows(folder)
    nodes = ir["nodes"]
    assert {f["function"] for f in capture.evidence["functions"]} == {
        "cg_hoist_array_types_disjoint", "cg_unsigned", "cg_type_kind",
        "cg_size", "cg_owner", "cg_aggregate", "wc_bytes",
    }
    changes = []
    for name in ("cg_size", "cg_unsigned"):
        calls = [node for node in nodes.values()
                 if node["kind"] == 20 and ir["tokens"][node["token"]]["text"] == name]
        assert len(calls) == 2
        for call in calls:
            receiver = nodes[call["first"]]
            index = nodes[receiver["next"]]
            changes.extend([(call, "type_id", 4), (receiver, "type_id", 4),
                            (index, "type_id", 4), (receiver, "next", -1)])
    reject_ir(ir, root, changes)


def mutations(folder, record):
    reject_wasm(folder, record, [
        ("skip the negative guard", "2001420053047f4101", "2001420053047f4100"),
        ("different element kinds", "20082009510d00", "20082009520d00"),
    ], "cut")
    reject_wasm(folder, record, [
        ("ask for the same width twice", "10db0e2000200710db0e", "10db0e2000200610db0e"),
        ("ask for the same sign twice", "10d90e2000200710d90e", "10d90e2000200610d90e"),
    ], "compiled")
    reject_wasm(folder, record, [
        ("wrong size in the callee", "00420a51450d0042082102", "00420a51450d0042042102"),
    ], "width", callee="cg_size")
    reject_wasm(folder, record, [
        ("check a different flag in the callee", "4201834200522102", "4202834200522102"),
    ], "unsigned", callee="cg_unsigned")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    rows(folder)
    mutations(folder, record)
