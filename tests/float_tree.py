"""The recursive check for trees of constants with a floating type."""
import json
from pathlib import Path
import subprocess
import sys

from branch_walks import check_examples
from changes import reject_wasm
from literal_tree import capture_checks


def examples(folder):
    # The nested calls of a checked term go one level deeper per depth.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

    def row(kind, op=0, left=0, right=0, type_id=0, symbol=0):
        return f"[{op}n,0n,{kind}n,0n,0n,0n,0n,{left}n,{right}n,0n,{type_id}n,{symbol}n]"

    rows = "[" + ",".join([row(12), row(13), row(18, 22, 1), row(18, 48), row(19, 0, 0, 1), row(19, 0, 0, 3),
                           row(18, 22, 3), row(10, 0, 1, 1), row(17)]) + "]"
    types, names = "[[0n]]", "[[0n,0n,7n]]"
    answers = True, True, True, False, True, False, False, False, False
    check_examples(folder, [
        *((f"{rows},{types},{names},{i}n,0n", True, answer) for i, answer in enumerate(answers)),
        (f"{rows},{types},{names},2n,63n", True, True), (f"{rows},{types},{names},2n,64n", True, False),
        (f"{rows},{types},{names},0n,64n", True, True), (f"{rows},{types},{names},0n,65n", True, False),
        (f"{rows},{types},{names},9n,0n", False, "S.Fault{}"),
        (f"[{row(18, 22, 1)}],{types},{names},0n,0n", False, "S.Fault{}"),
        # A row that the check does not reach can hold any numbers, and so
        # can a column that it does not follow.
        (f"[{row(12, 0, 1, 1, 1, 1)}],{types},[],0n,0n", True, True),
        (f"[{row(12)},{row(17, 0, 0, 0, 0, 1)}],{types},[[0n]],0n,0n", True, True),
        (f"[{row(12)},{row(17, 0, 0, 0, 0, 1)}],{types},[[0n]],1n,0n", False, "S.Fault{}"),
        (f"[{row(17)}],{types},[[0n,0n,1n]],0n,0n", False, "S.Fault{}"),
        (f"[{row(17, 0, 0, 0, 20)},{row(10, 0, 0xffffffff)}],{types},[[0n,0n,1n]],0n,0n", False, "S.Fault{}"),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    examples(folder)
    call = "200242017c10ba04"
    load = "6a410410fd17410410fd17280200"
    for goal, cases in {
        "guards": [("later limit", "200242c000570d01", "200242c100570d01")],
        "loads": [("row width", "a72001a74106746a", "a72001a74105746a")],
        "numbers": [("float", "420d510d00", "420e510d00"), ("integer", "420c520d01", "420b520d01")],
        "names": [("name", "4211520d00", "4210520d00"), ("symbol table", "41f60210fd1741306a", "41f60210fd1741106a")],
        "declared": [("mutable flag", "420883420051", "420883420052"), ("variable", "420a510541000b", "420b510541000b"),
                     ("global flag", "420283420052", "420183420052"), ("type column", "4130" + load + "ac10b104", "4134" + load + "ac10b104"),
                     ("other float type", "200a420b51", "200a420c51"), ("declaration without type", "0541000b450d00", "0541010b450d00")],
        "decides": [("deeper value", call + "21030c020b", "200242007c10ba0421030c020b")],
        "prefixes": [("operator", "4216520d00", "4215520d00"), ("operand", "4124" + load + "ac" + call + "21030c010b",
                     "4128" + load + "ac" + call + "21030c010b")],
        "second": [("same depth", call + "0541000b", "200242007c10ba040541000b")],
        "both_operands": [("failed operand", "0541000b21030c010b", "0541010b21030c010b")],
        "binary_step": [("other nodes", "410021030c000b", "410121030c000b")],
    }.items():
        reject_wasm(folder, record, cases, goal=f"FloatTreeCall.{goal}", isolated=True)
