"""Cross-check LEB slice writers at the source, execution and ABI boundaries."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    signed = record["function"] == "wb_slice_s"
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    store = nodes[nodes[loop["right"]]["first"]]
    advance = nodes[store["next"]]
    shift = nodes[advance["next"]]
    payload = nodes[nodes[store["right"]]["left"]]
    final = nodes[loop["next"]]
    place = nodes[final["left"]]
    reject_ir(ir, root, [
        (ir["types"][captured.offset_ref], "flags", 4),
        (nodes[loop["left"]], "integer", 39),
        (nodes[payload["right"]], "integer", 0),
        (nodes[advance["left"]], "symbol", nodes[shift["left"]]["symbol"]),
        (nodes[shift["right"]], "integer", 8),
        (nodes[place["right"]], "integer", 22),
        (nodes[final["next"]], "integer", 35),
    ])
    changes = [
        ("continuation flag", "42800184", "42810184"),
        ("payload mask", "42ff008342", "42fe008342"),
        ("byte offset", "20083a0000", "20083a0001"),
        ("cursor increment", "42017c2105", "42027c2105"),
        ("offset cell", "2003370300", "2003370301"),
        ("final bounds", "4220885a04", "4220885604"),
    ]
    if signed:
        changes += [("signed cutoff", "4240530d00", "4241530d00"),
                    ("arithmetic shift", "4207872103", "4207882103")]
    else:
        changes += [("unsigned cutoff", "428001540d01", "428101540d01"),
                    ("logical shift", "4207882103", "4207872103")]
    reject_wasm(folder, record, changes, goal="matched")
