"""Check cache hits, invalidation, typed stores and the complete row frame."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm


CASES = {
    "cc_memo_prepare": [
        ("guard equality reversed", "2001a747450d", "2001a746450d"),
        ("stale flags become one", "2102410021032002", "2102410121032002"),
        ("store to the tag instead", "41a4016a4104", "41a0016a4104"),
        ("store outside the flag slot", "3602000b0c00", "3602040b0c00"),
        ("partial write", "3602000b0c00", "3a00000b0c00"),
    ],
}


def stores(folder):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for name in ("Wasm", "Semantics", "Signed", "Bits"):
            shutil.copyfile(folder / f"{name}.bend", path / f"{name}.bend")
        shutil.copyfile(Path(__file__).with_name("edit32.bend"), path / "Verify.bend")
        subprocess.run(["bend", "Verify.bend", "--verdict"], check=True, cwd=path)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    assert record["signature"]["revision"] == 5
    assert {"translation", "preservation", "total", "execution", "compiled", "certified"} <= record["checks"].keys()
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if name == "cc_memo_prepare":
        stores(folder)
        ir, root, _ = checked_rows(folder)
        nodes = ir["nodes"]
        ret = nodes[nodes[root]["right"]]["first"]
        branch = nodes[nodes[ret]["first"]]
        assign = nodes[nodes[branch["right"]]["first"]]
        other = nodes[assign["next"]]
        left, right = nodes[assign["left"]], nodes[other["left"]]
        field = nodes[left["symbol"]]
        index = nodes[right["left"]]
        base = nodes[nodes[index["left"]]["left"]]
        reject_ir(ir, root, [
            (field, "integer", field["integer"] + 1),
            (ir["types"][base["type_id"]], "flags", 4),
            (right, "symbol", left["symbol"]),
            (other, "right", assign["right"]),
            (other, "integer", 26),
        ])
    if record["wasm"]["optimization"] == 2:
        reject_wasm(folder, record, CASES[name])
