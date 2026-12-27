"""One module variable grows and stores an index into a second one."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from root_read import wrong_result

ROOT = Path(__file__).resolve().parents[1]


def changed_source(folder):
    ir, root, captured = checked_rows(folder)
    assert captured.reading == "$=" and captured.projected["variables"]
    nodes = ir["nodes"]
    by_text = {}
    for shown in captured.evidence["nodes"]:
        if root <= shown["id"] < nodes[root]["next"]:
            word = ir["tokens"][shown["token"]]["text"]
            by_text.setdefault(word, []).append(nodes[shown["id"]])
    either, = by_text["||"]
    limit, = by_text["<="]
    present, = by_text[">="]
    resize, = by_text["resize"]
    push, = by_text["push"]
    store, = by_text["="]
    left, = by_text["left_tid"]
    right, = by_text["right_tid"]
    first = nodes[nodes[root]["right"]]["first"]
    grow = nodes[first]["next"]
    known = nodes[grow]["next"]
    target, records = nodes[resize["first"]], nodes[push["first"]]
    size = nodes[target["next"]]
    fill = nodes[size["next"]]
    reject_ir(ir, root, [
        (either, "integer", 52), (limit, "integer", 39), (present, "integer", 40),
        (target, "symbol", records["symbol"]), (target, "type_id", records["type_id"]),
        (resize, "symbol", -1), (nodes[size["right"]], "integer", 2),
        (nodes[fill["left"]], "integer", 2), (push, "symbol", -1),
        (left, "symbol", right["symbol"]),
    ])
    reject_stale_source(folder, ir, root, captured, [
        (nodes[first], "next", known), (size, "next", -1),
        (nodes[grow], "next", store["id"]), (nodes[known], "next", push["id"]),
        (store, "next", -1),
    ])


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert set(receipt["claims"]) == {"operation"} and "partial" not in receipt
    assert receipt["contracts"]["entry"] and {"satisfiable", "total", "execution"} <= receipt["checks"].keys()
    layout = receipt["signature"]["projected"]
    emission = receipt["signature"]["emission"]
    fields = {f["name"]: f for f in layout["observed"]}
    ids, ops = fields["watch_chk_op_by_sym"], fields["watch_chk_op_recs"]
    assert emission["fits"] == emission["revises"] == [ids["ordinal"]]
    assert emission["pushes"] == [ops["ordinal"]] and emission["rows"] == [[ops["ordinal"], 1]]
    assert receipt["wasm"]["procedure"]["rows"] == [[ops["offset"], 1]]
    changed_source(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    # Keep the original program but claim that the stored index is the
    # length of the symbol table instead of the operation table.
    wrong_result(folder, "(Semantics_3a_rows x2)", "(Semantics_3a_rows x1)")
    reject_wasm(folder, receipt, [
        ("skip growth at equality", "200057450d00", "200053450d00"),
        ("grow the other module array", "4180a101411810fd172106", "4198a101411810fd172106"),
        ("fill with zero", "427fa72107", "4200a72107"),
        ("overwrite the header base", "20062009360204", "20062009360200"),
        ("replace index zero", "41004e450d", "41004a450d"),
        ("store the symbol count", "4198a101411810fd172207", "4180a101411810fd172207"),
        ("repeat the right type", "21082002a72109", "21082003a72109"),
        ("publish over the wrong word", "20062008360204", "20062008360200"),
    ], "same")
