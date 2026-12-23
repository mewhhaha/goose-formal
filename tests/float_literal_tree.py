"""The recursive check for floating literal expressions, with its two other queries."""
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

    def row(kind, op=0, left=0, right=0, type_id=0, symbol=0, flags=0, last=0, third=0):
        return f"[{op}n,{flags}n,{kind}n,0n,0n,{last}n,0n,{left}n,{right}n,{third}n,{type_id}n,{symbol}n]"

    rows = "[" + ",".join([row(12, type_id=5), row(13, type_id=10), row(18, 22, 1), row(18, 48), row(19, 21, 0, 1, 10), row(19, 21, 0, 3, 10),
                           row(19, 21, 0, 0, 5), row(19, 21, 0, 1, 5), row(19, 26, 0, 1, 10), row(11, flags=64, last=4), row(11, last=4),
                           row(27, right=1, third=3), row(27, right=1, third=2), row(10, 0, 1, 1), row(17, type_id=10)]) + "]"
    types, names = "[" + ",".join(["[0n]"] * 12) + "]", "[[0n,0n,13n]]"
    answers = True, True, True, False, True, False, True, False, False, True, False, False, True, False, False
    check_examples(folder, [
        *((f"{rows},{types},{names},{i}n,0n", True, answer) for i, answer in enumerate(answers)),
        (f"{rows},{types},{names},4n,63n", True, True), (f"{rows},{types},{names},4n,64n", True, False),
        (f"{rows},{types},{names},6n,63n", True, False), (f"{rows},{types},{names},6n,62n", True, True),
        (f"{rows},{types},{names},0n,64n", True, True), (f"{rows},{types},{names},0n,65n", True, False),
        (f"{rows},{types},{names},15n,0n", False, "S.Fault{}"),
        (f"[{row(18, 22, 1)}],{types},{names},0n,0n", False, "S.Fault{}"),
        # Arithmetic reads the types of both operands first, so these
        # links must select a row even where a negative one would end a walk.
        (f"[{row(19, 21, 0xffffffff, 1, 10)},{row(13, type_id=10)}],{types},{names},0n,0n", False, "S.Fault{}"),
        # A row that the check does not reach can hold any numbers, and so
        # can a column that it does not follow.
        (f"[{row(12, 0, 1, 1, 20, 1, 64, 1, 1)}],{types},[],0n,0n", True, True),
        (f"[{row(12)},{row(17, type_id=10, symbol=1)}],{types},[[0n]],0n,0n", True, True),
        (f"[{row(12)},{row(17, type_id=10, symbol=1)}],{types},[[0n]],1n,0n", False, "S.Fault{}"),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder, count=7)
    examples(folder)
    call = "200242017c10b904"
    load = "6a410410fd17410410fd17280200"
    numeric = "ac10b104210b0240200b420a51047f410105200b420b510b21"
    for goal, cases in {
        "guards": [("later limit", "200242c000570d01", "200242c100570d01")],
        "loads": [("row width", "a72001a74106746a", "a72001a74105746a")],
        "numbers": [("float", "420d510d00", "420e510d00"), ("integer", "420c520d01", "420b520d01")],
        "names": [("name", "4211520d00", "4210520d00"), ("type column", "4130" + load + numeric + "04", "4134" + load + numeric + "04")],
        "judges": [("other float type", "420b510b21040c", "420c510b21040c"),
                   ("symbol table", "41f60210fd1741306a", "41f60210fd1741106a")],
        "declared": [("mutable flag", "420883420051", "420883420052"), ("variable", "420a510541000b", "420b510541000b"),
                     ("declaration without type", "0541000b450d00", "0541010b450d00"),
                     ("deeper value", call + "21030c020b", "200242007c10b90421030c020b")],
        "lasts": [("tail flag", "42c000834200510d00", "42c100834200510d00"), ("last statement", "411c" + load, "4118" + load)],
        "branches": [("conditional", "421b520d00", "421a520d00")],
        "otherwise": [("other arm", "412c" + load + "ac" + call + "0541000b", "4128" + load + "ac" + call + "0541000b")],
        "prefixes": [("operator", "4216520d00", "4215520d00")],
        "operates": [("remainder", "4219520d01", "421a520d01"), ("division", "4218510d00", "421b510d00")],
        "reads": [("operand type", "4130" + load + "2104", "4134" + load + "2104")],
        "owns": [("integer check", "200242017c10b204", "200242007c10b204")],
        "lefts": [("last integer type", "4209570541000b2106", "4208570541000b2106")],
        "rights": [("last integer type", "4209570541000b2107", "4208570541000b2107")],
    }.items():
        reject_wasm(folder, record, cases, goal=f"FloatLiteralCall.{goal}", isolated=True)
