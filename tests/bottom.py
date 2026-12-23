"""The check whether control can leave a node at its end, bounded by the number of rows."""
import json
from pathlib import Path
import subprocess
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


def capture_checks(folder):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    fn = nodes[root]
    first = nodes[nodes[fn["right"]]["first"]]
    guard, binding = nodes[first["left"]], nodes[first["next"]]
    index, zero = nodes[guard["left"]], nodes[guard["right"]]
    assert index["kind"] == 17 and zero["integer"] == 0 and binding["kind"] == 10
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == fn["symbol"]
             and nodes[n["first"]]["symbol"] == nodes[fn["first"]]["symbol"]]
    # The source changes in depth_queries.py cover the row bound itself.
    # Here the checked nodes of its guard and first row must stay as they are.
    reject_ir(ir, root, [
        (guard, "integer", 40), (index, "symbol", nodes[fn["first"]]["symbol"]), (zero, "integer", 1),
        (zero, "kind", 17), (binding, "flags", binding["flags"] | 1), (binding, "right", -1),
    ])
    return len(calls)


def examples(folder):
    # The nested calls of a checked term go one level deeper per row.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    none = "Z.weight(31n)"

    def row(kind, last=none, right=none, third=none, symbol=none, flags=None):
        last, right, third, symbol = (n if n == none else f"{n}n" for n in (last, right, third, symbol))
        flags = f"Z.weight({flags}n)" if flags else "0n"
        return f"[0n,{flags},{kind}n,0n,0n,{last},0n,0n,{right},{third},0n,{symbol}]"

    rows = "[" + ",".join([
        row(33), row(17), row(11, 0), row(11), row(11, 0, flags=25), row(27, right=0, third=2), row(27, right=0, third=1),
        row(27, right=0), row(20, symbol=0), row(20, symbol=1), row(20, symbol=2), row(20), row(34), row(35), row(11, 5),
        row(17, flags=36), row(3, flags=36), row(43, flags=36)]) + "]"
    names = "[" + ",".join(f"[0n,0n,0n,0n,0n,{flags}n,0n,0n,0n,{index}n]" for flags, index in [(64, 4), (64, 6), (0, 5)]) + "]"
    answers = True, False, True, False, False, True, False, False, True, False, False, False, True, True, True, True, False, False
    check_examples(folder, [
        *((f"{rows},{names},{i}n", True, answer) for i, answer in enumerate(answers)),
        (f"{rows},{names},18n", False, "S.Fault{}"),
        (f"[{row(20, symbol=1)}],[Nil{{}}],0n", False, "S.Fault{}"),
        # A path through every row still ends. One that comes back does not.
        (f"[{row(11, 1)},{row(11, 2)},{row(33)}],Nil{{}},0n", True, True),
        (f"[{row(11, 0)}],Nil{{}},0n", False, "S.Fault{}"),
        (f"[{row(11, 1)},{row(11, 0)}],Nil{{}},1n", False, "S.Fault{}"),
        # The condition follows the last row of a block that a jump can
        # leave early, although the check does not. A cycle there is not
        # allowed. Links in columns that no route names can hold anything.
        (f"[{row(11, 0, flags=25)}],Nil{{}},0n", False, False),
        (f"[{row(33, 9, 9, 9, 9)}],Nil{{}},0n", True, True),
        (f"[{row(17, 0, 0, 0, 9)}],Nil{{}},0n", True, False),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    examples(folder)
    for goal, cases in {
        "guards": [("positive index", "20014200590d", "20014200550d")],
        "loads": [("row width", "a72001a74106746a", "a72001a74105746a")],
        "halts": [("diverging flag", "42808080808002834200510d00", "42808080808002834200520d00"), ("function", "4203510d00", "4204510d00"),
                  ("continue", "4223520d01", "4224520d01"), ("closed answer", "0b410121020c010b", "0b410021020c010b")],
        "blocks": [("early flag", "428080801083420052", "428080801083420051"), ("first row", "411c6a410410fd17410410fd17280200ac",
                                                                                  "41186a410410fd17410410fd17280200ac")],
        "ifs": [("missing else", "41004e047f", "41004a047f"), ("first branch", "41286a410410", "41246a410410")],
        "thirds": [("same branch", "412c6a410410fd17410410fd17280200ac", "41286a410410fd17410410fd17280200ac")],
        "operands": [("open branch", "10ac040541000b21020c010b", "10ac040541010b21020c010b")],
        "calls": [("symbol table", "41306a", "41106a"), ("builtin flag", "42c00083", "42c10083"), ("second builtin", "4205510b", "4206510b")],
    }.items():
        reject_wasm(folder, record, cases, goal=goal, isolated=True)
