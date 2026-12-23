"""The recursive check for trees of integer literals and its depth limit."""
import json
from pathlib import Path
import subprocess
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


def capture_checks(folder, count=4):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    fn = nodes[root]
    first = nodes[nodes[fn["right"]]["first"]]
    guard = nodes[first["left"]]
    low, over = nodes[guard["left"]], nodes[guard["right"]]
    node, depth, last = nodes[low["left"]], nodes[over["left"]], nodes[over["right"]]
    assert last["integer"] == 64
    # Every call moves one level down. Its depth cannot read the new row.
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == fn["symbol"]
             and nodes[nodes[nodes[n["first"]]["next"]]["next"]]["kind"] == 19]
    steps = [nodes[nodes[nodes[n["first"]]["next"]]["next"]] for n in calls]
    steps = [n for n in steps if nodes[n["left"]]["symbol"] == depth["symbol"]]
    assert len(steps) == count
    reject_ir(ir, root, [change for step in steps for change in [
        (nodes[step["left"]], "symbol", node["symbol"]), (step, "right", step["left"])]])
    # Nothing else bounds the calls, so the capture needs this exact guard.
    reject_ir(ir, root, [
        (guard, "integer", 52), (over, "integer", 41), (depth, "symbol", node["symbol"]),
        (last, "integer", 63), (last, "integer", 254), (last, "kind", 17),
    ])


def examples(folder):
    # The nested calls of a checked term go one level deeper per depth.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

    def row(kind, op=0, left=0, right=0, symbol=0):
        return f"[{op}n,0n,{kind}n,0n,0n,0n,0n,{left}n,{right}n,0n,0n,{symbol}n]"

    rows = "[" + ",".join([row(12), row(13), row(18, 22), row(18, 48, 1), row(18, 21),
                           row(19), row(19, 0, 0, 1), row(18, 22, 7), row(17)]) + "]"
    names = "[[0n,0n,0n,0n,0n,2n]]"
    answers = True, False, True, False, False, True, False, False, False
    check_examples(folder, [
        *((f"{rows},{names},{i}n,0n", True, answer) for i, answer in enumerate(answers)),
        (f"{rows},{names},2n,63n", True, True), (f"{rows},{names},2n,64n", True, False),
        (f"{rows},{names},0n,64n", True, True), (f"{rows},{names},0n,65n", True, False),
        (f"{rows},{names},9n,0n", False, "S.Fault{}"),
        (f"[{row(18, 22, 1)}],{names},0n,0n", False, "S.Fault{}"),
        # A row that the check does not reach can hold any numbers, and so
        # can a column that it does not follow.
        (f"[{row(12, 0, 0, 1)}],{names},0n,0n", True, True),
        (f"[{row(12, 0, 1, 1, 1)},{row(17, 0, 0, 0, 1)}],{names},0n,0n", True, True),
        (f"[{row(12, 0, 1, 1, 1)},{row(17, 0, 0, 0, 1)}],{names},1n,0n", False, "S.Fault{}"),
        (f"[{row(17)}],[[0n,0n,1n,0n,0n,2n]],0n,0n", False, "S.Fault{}"),
        # The limit also ends the demand for valid links, one row later.
        (f"[{row(18, 22, 1)},{row(18, 22, 9)}],{names},0n,63n", False, False),
        (f"[{row(18, 22, 1)},{row(18, 22, 9)}],{names},0n,64n", True, False),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    examples(folder)
    call = "200242017c10b204"
    for goal, cases in {
        "guards": [("later limit", "200242c000570d01", "200242c100570d01")],
        "loads": [("row width", "a72001a74106746a", "a72001a74105746a")],
        "prefixes": [("operator", "4230520d01", "4231520d01"), ("operand", "41246a410410fd17410410fd17280200ac" + call + "21030c010b",
                      "41286a410410fd17410410fd17280200ac" + call + "21030c010b")],
        "second": [("same depth", call + "0541000b", "200242007c10b2040541000b")],
        "operands": [("failed operand", "0541000b21030c010b", "0541010b21030c010b")],
        "names": [("symbol table", "41306a", "41106a")],
        "declaration": [("global flag", "420283420052", "420183420052"), ("mutable flag", "420883420051", "420883420052"),
                        ("declaration without type", "0541000b450d00", "0541010b450d00"),
                        ("deeper value", call + "21030c020b", "200242007c10b20421030c020b")],
    }.items():
        reject_wasm(folder, record, cases, goal=f"LiteralCall.{goal}", isolated=True)
