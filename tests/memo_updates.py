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
    "cc_memo_set2": [
        ("clear one bit", "4103200274", "4101200274"),
        ("short complement", "74417f7371", "74411f7371"),
        ("OR instead of XOR", "74417f7371", "74417f7271"),
        ("shift the count instead of the value", "200320027472", "200220027472"),
        ("store outside the flag slot", "20053602000b0b", "20053602040b0b"),
    ],
    "cc_memo_set_bool": [
        ("true encoded as false", "410221040c01", "410121040c01"),
        ("false encoded as three", "410121040b0240", "410321040b0240"),
        ("change the shift", "200420077472", "200420047472"),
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
    else:
        ir, root, _ = checked_rows(folder)
        nodes = ir["nodes"]
        call = nodes[nodes[nodes[root]["right"]]["first"]]
        if name == "cc_memo_set2":
            store = nodes[call["next"]]
            mask = nodes[nodes[nodes[store["right"]]["left"]]["right"]]
            assert ir["tokens"][mask["token"]]["text"] == "~"
            reject_ir(ir, root, [
                (mask, "integer", 47),
                (mask, "type_id", 9),
                (mask, "symbol", call["symbol"]),
                (nodes[mask["left"]], "type_id", 9),
                (mask, "right", mask["left"]),
                (call, "symbol", nodes[root]["symbol"]),
            ])
        else:
            arg = nodes[call["first"]]
            for _ in range(3):
                arg = nodes[arg["next"]]
            assert arg["kind"] == 27
            reject_ir(ir, root, [
                (nodes[arg["left"]], "type_id", 8),
                (nodes[arg["right"]], "type_id", 9),
                (nodes[nodes[arg["third"]]["first"]], "type_id", 4),
            ])
    if record["wasm"]["optimization"] == 2:
        # Bend needs over 14 GB to print the wrong mask of this one.
        reject_wasm(folder, record, CASES[name], isolated=name == "cc_memo_set2")
