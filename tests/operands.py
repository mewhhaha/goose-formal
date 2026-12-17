"""Exercise both append counts, callee walks and original-table reads."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm

ROOT = Path(__file__).resolve().parents[1]


def reservation(folder, record):
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "short"
        shutil.copytree(folder, case)
        path = case / "receipt.json"
        target = dict(record["wasm"])
        assert target.pop("reserved_rows") in (2, 3)
        target["reserved_row_bytes"] = 64
        path.write_text(json.dumps(dict(record, wasm=target)))
        result = subprocess.run([ROOT / "gooxedo", "replay", path, "--kernel-only"],
                                capture_output=True, text=True)
        if not result.returncode or "missing row reservation" not in result.stderr:
            raise AssertionError(f"shortened maximum reservation: {result.stderr[-350:]}")
        print("Rejected a reservation sized only for the fallback")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reservation(folder, record)
    array = record["function"] == "operation_array_operand"
    ir, root, capture = checked_rows(folder)
    nodes = ir["nodes"]
    children = {nodes[fn["root"]]["symbol"] for fn in capture.evidence["functions"][1:]}
    calls = [node for node in nodes.values() if node["kind"] == 20 and node["symbol"] in children
             and node["id"] > root]
    assert len(calls) == 3
    changes = []
    for call in calls:
        arg = nodes[nodes[call["first"]]["next"]]
        changes.extend([(arg, "type_id", 9), (call, "type_id", 4), (arg, "coerced_type", 9)])
    if not array:
        field, = [node for node in nodes.values() if node["id"] > root and node["kind"] == 21
                  and node["type_id"] == 4]
        changes.extend([(field, "type_id", 8), (field, "coerced_type", 9)])
    reject_ir(ir, root, changes)

    cases = [("type bound", "220720064220885a", "2207200642208856"),
             ("fallback tag", "200842112006", "200842122006")]
    if array:
        cases += [("array tag", "420551", "420451"), ("slice tag", "420651", "420551"),
                  ("wrong index argument", "20002001200310", "20002001200210")]
    else:
        cases += [("struct tag", "42085245", "42095245"),
                  ("field bound", "200320054220885a", "2003200542208856"),
                  ("old row stride", "4106746a", "4105746a"),
                  ("kind as token", "41c00010fd1741146a", "41c00010fd1741106a"),
                  ("unsigned field token", "280200ac10", "280200ad10")]
    reject_wasm(folder, record, cases, "observed")
    reject_wasm(folder, record, [("reference link", "41086a410810", "41106a410810")],
                "step", callee="operation_value_type")
    reject_wasm(folder, record, [("reference tag", "420751", "420851")],
                "stop", callee="operation_value_type")
    if array:
        target = "operation_index"
        edits = [("right link aliases left", "41286a", "41246a"),
                 ("store to original prefix", "2004a72006a7410674", "2004a72001a7410674")]
    else:
        target = "operation_member"
        edits = [("wrong link", "41246a", "41286a"),
                 ("store to original prefix", "2006a72005a7410674", "2006a72001a7410674")]
    reject_wasm(folder, record, edits, "observed", callee=target)
