"""One store can notify an observer or publish a root, then grow the stamp table."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm, tell_apart
from root_read import wrong_result

ROOT = Path(__file__).resolve().parents[1]


def changed_source(folder):
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    by_text = {}
    for shown in captured.evidence["nodes"]:
        if root <= shown["id"] < nodes[root]["next"]:
            word = ir["tokens"][shown["token"]]["text"]
            by_text.setdefault(word, []).append(nodes[shown["id"]])
    changed, = by_text["!="]
    read, = by_text["<"]
    active, = by_text["=="]
    grow, = by_text["<="]
    epoch, = by_text["held_epoch"]
    advance, = [n for n in by_text["+="] if n["left"] == epoch["id"]]
    publish, = [n for n in by_text["life_mark_dirty_groot"] if n["first"] != -1]
    write, = [n for n in by_text["="] if n["next"] == publish["id"]]
    guard = nodes[publish["next"]]
    tick = nodes[guard["next"]]
    stamp = nodes[tick["left"]]
    store = nodes[tick["next"]]
    resize, = by_text["resize"]
    table = nodes[resize["first"]]
    size = nodes[table["next"]]
    fill = nodes[size["next"]]
    reject_ir(ir, root, [
        (changed, "integer", 37), (read, "integer", 41), (active, "integer", 38),
        (epoch, "symbol", stamp["symbol"]), (grow, "integer", 39), (resize, "symbol", -1),
        (fill, "integer", 1), (nodes[tick["right"]], "integer", 2),
        (nodes[store["right"]], "symbol", epoch["symbol"]),
    ])
    # The reader can still describe each shorter procedure. None matches
    # the source text of the store, including the two unconditional writes.
    tell_apart(ir, root, captured, [(publish, "next", tick["id"])])
    reject_stale_source(folder, ir, root, captured, [
        (advance, "next", -1), (write, "next", guard["id"]),
        (size, "next", -1),
        (guard, "next", store["id"]), (tick, "next", -1),
    ])


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert set(receipt["claims"]) == {"contents"} and "partial" not in receipt
    assert receipt["contracts"]["entry"] and {"satisfiable", "total", "calls", "execution"} <= receipt["checks"].keys()
    changed_source(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    # Leave the global clock intact, recording the old stamp in the new row.
    grown = ")))) (Bits_3a_low BACKEND_3a_k64 x9) (.Zero, ()) "
    wrong_result(folder, grown + "(Semantics_3a_sum BACKEND_3a_k64 x1 (.Succ, ((.Zero, ()), ())))", grown + "x1")
    reject_wasm(folder, receipt, [
        ("advance on equal contents", "ac200252450d", "ac200251450d"),
        ("read one mark too far", "42208853054100", "42208857054100"),
        ("store the root as its own contents", "2002a72104200341", "2001a72104200341"),
        ("compare the revised value to itself", "41146a410410fd17410410fd17280200", "41106a410410fd17410410fd17280200"),
        ("mark another flag", "41027241ff0171", "41017241ff0171"),
        ("skip growth at equality", "200157450d", "200153450d"),
        ("fill with one", "4200210d2003280214", "4201210d2003280214"),
        ("overwrite the header base", "20032005360204", "20032005360200"),
    ], "same")
