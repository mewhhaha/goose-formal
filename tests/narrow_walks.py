"""Check signed linked cursors in both the checked tree and actual Wasm."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def cursor(folder):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    decl, = (n for n in nodes.values() if n["next"] == loop["id"] and n["kind"] == 10)
    step, = (n for n in nodes.values() if n["kind"] == 36)
    guard = nodes[loop["left"]]
    link = nodes[step["right"]]
    index = nodes[nodes[link["left"]]["right"]]
    reject_ir(ir, root, [
        (decl, "type_id", 5), (nodes[decl["right"]], "type_id", 5),
        (nodes[guard["left"]], "type_id", 5), (nodes[guard["right"]], "type_id", 5),
        (index, "type_id", 5), (index, "symbol", -1), (link, "type_id", 5),
        (nodes[step["left"]], "symbol", -1), (nodes[step["left"]], "type_id", 5),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    cursor(folder)
    if record["function"] in ("check_init_binding", "cg_record_initializer"):
        reject_wasm(folder, record, [
            ("wrong miss", "427f21030c00", "420021030c00"),
            ("node stride", "2001a74106746a41c0", "2001a74105746a41c0"),
            ("head column", "41186a410410fd17410410fd172802002107", "411c6a410410fd17410410fd172802002107"),
        ], "load")
        if record["function"] == "cg_record_initializer":
            result = ("right child", "41286a410410fd17410410fd17280200ac2103",
                      "41246a410410fd17410410fd17280200ac2103")
        else:
            result = ("index", "2007ac21030c03", "2006ac21030c03")
        reject_wasm(folder, record, [
            ("unsigned symbol", "ac200251450d00", "ad200251450d00"),
            ("changed key", "ac200251450d00", "ac200151450d00"),
            result,
        ], "next")
        return
    reject_wasm(folder, record, [
        ("seed stride", "41256c6a4125", "41246c6a4125"),
        ("skip cursor zero", "20044100480d01", "200441004c0d01"),
    ], "load")
    reject_wasm(folder, record, [
        ("unsigned address", "2004ac2207", "2004ad2207"),
        ("next link stride", "21072006a72007a7411b6c", "21072006a72007a7411a6c"),
        ("wrong hit", "410121020c03", "410021020c03"),
    ], "next")
