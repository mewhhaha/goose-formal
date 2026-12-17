"""Exercise the slice, scalar fields and call path of the prescan writer."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    inline = receipt["function"] == "cg_scan_print_root"
    ir, root, body = checked_rows(folder)
    assert body.slice_edit and body.revision == 9
    nodes = ir["nodes"]
    index, = (n for n in nodes.values() if n["kind"] == 22)
    table = nodes[index["left"]]
    packed, = (n for n in nodes.values() if n["kind"] == 21 and n["left"] == index["id"])
    patch, = (n for n in nodes.values() if n["kind"] == 36 and n["left"] == packed["id"])
    ret, = (n for n in nodes.values() if n["kind"] == 33 and n["first"] < 0)
    reject_ir(ir, root, [
        (table, "symbol", -1), (table, "type_id", 5), (index, "type_id", 5),
        (nodes[index["right"]], "type_id", 4), (packed, "symbol", table["symbol"]),
        (patch, "integer", 32), (patch, "symbol", 0), (ret, "symbol", -1),
        (nodes[patch["right"]], "type_id", 4), (ir["types"][table["type_id"]], "flags", 4),
    ])
    # The kernel also has to recover the owner of the scalar assignments.
    cap = json.loads((folder / "capture.json").read_bytes())
    layout = cap["functions"][0]["projected"]
    kernel.projected_fields(cap, layout)
    archived = {n["id"]: n for n in cap["nodes"]}
    scalar = next(archived[n["left"]] for n in archived.values()
                  if n["kind"] == 36 and n["id"] != patch["id"])
    owner = archived[archived[scalar["left"]]["left"]]
    owner["symbol"] = -1
    try:
        kernel.projected_fields(cap, layout)
    except ValueError as exc:
        assert "record assignment beside a slice" in str(exc), exc
    else:
        raise AssertionError("accepted an unrelated scalar store in the slice frame")
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if inline:
        cases = [
            ("wrong worker flag", "41ee006a", "41ec006a"),
            ("skip node zero", "4200530d00", "4200570d00"),
            ("wrong patch tag", "420a842105", "420b842105"),
        ]
    else:
        with tempfile.TemporaryDirectory() as work:
            case = Path(work) / "proof"
            shutil.copytree(folder, case)
            shutil.copyfile(Path(__file__).with_name("slice_frame.bend"), case / "slice_frame.bend")
            subprocess.run(["bend", "slice_frame.bend", "--verdict"], check=True, cwd=case)
        cases = [
            ("invert the full test", "520d00", "510d00"),
            ("clear overflow", "41012106", "41002106"),
            ("change the row index", "2004a72003a7", "2004a72001a7"),
            ("change the stride", "a74103746a", "a74102746a"),
            ("shift by five", "420486", "420586"),
            ("increment by two", "42017c", "42027c"),
            ("overwrite capacity", "41dc006a410810fd172105", "41d4006a410810fd172105"),
        ]
    reject_wasm(folder, receipt, cases, "words")
