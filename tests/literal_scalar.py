"""The check for a literal operand, which starts two recursive queries at depth zero."""
import json
from pathlib import Path
import subprocess
import sys

from branch_walks import check_examples
from changes import reject_wasm


def examples(folder):
    # The nested calls of a checked term go one level deeper per depth.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

    def row(kind, op=0, left=0, right=0, type_id=0, symbol=0):
        return f"[{op}n,0n,{kind}n,0n,0n,0n,0n,{left}n,{right}n,0n,{type_id}n,{symbol}n]"

    rows = "[" + ",".join([row(12, 0, 0, 0, 5), row(12, 0, 0, 0, 11), row(13, 0, 0, 0, 5), row(13, 0, 0, 0, 10), row(12),
                           row(18, 22, 0, 0, 5), row(18, 48, 0, 0, 5), row(18, 48, 0, 0, 10), row(18, 22, 5, 0, 9),
                           row(17, 0, 0, 0, 5), row(17, 0, 0, 0, 5, 1), row(12, 0, 0, 0, 1)]) + "]"
    names = "[[0n,0n,0n,0n,0n,256n],[0n,0n,0n,0n,0n,0n]]"
    types = "[" + ",".join(["[0n]"] * 12) + "]"
    answers = True, True, False, True, False, True, True, False, True, True, False, False
    check_examples(folder, [
        *((f"{rows},{types},{names},{i}n", True, answer) for i, answer in enumerate(answers)),
        (f"{rows},{types},{names},12n", False, "S.Fault{}"),
        (f"[{row(12, 0, 0, 0, 12)}],[],[],0n", False, "S.Fault{}"),
        (f"[{row(18, 22, 1, 0, 5)}],[],[],0n", False, "S.Fault{}"),
        # The condition also covers rows that a test before the trees skips.
        (f"[{row(18, 22, 1)}],[],[],0n", False, False),
        (f"[{row(17, 0, 0, 0, 5)}],[],[],0n", False, "S.Fault{}"),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    examples(folder)
    literals, floats = "10b204", "10ba04"
    for goal, cases in {
        "opens": [("literal parameter", "41012102", "41002102")],
        "loads": [("row width", "a72001a74106746a", "a72001a74105746a"), ("type column", "41306a", "41346a")],
        "words": [("first integer", "420259", "420359"), ("last integer", "420957", "420857")],
        "first_tree": [("deeper literals", "4200" + literals, "4201" + literals)],
        "no_tree": [("other types", literals + "0541000b", literals + "0541010b")],
        "chosen": [("small float", "420a51", "420951"), ("large float", "420b51", "420c51")],
        "second_tree": [("deeper numbers", "4200" + floats, "4201" + floats)],
        "last_no": [("no number", floats + "0541000b", floats + "0541010b")],
    }.items():
        reject_wasm(folder, record, cases, goal=goal, isolated=True)
