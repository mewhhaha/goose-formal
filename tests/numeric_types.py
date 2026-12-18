"""First-width selection, fixed range capture and optimized branch checks."""
import json
from pathlib import Path
import subprocess

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


def capture_checks(folder):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 29)
    span = nodes[loop["left"]]
    start, limit = nodes[span["left"]], nodes[span["right"]]
    base, width = nodes[limit["left"]], nodes[limit["right"]]
    ty, = (n for n in nodes.values() if n["kind"] == 4 and n["type_id"] == 5)
    reject_ir(ir, root, [
        (limit, "integer", 22), (limit, "left", limit["right"]), (limit, "right", span["left"]),
        (base, "symbol", ty["symbol"]), (start, "symbol", ty["symbol"]),
        (width, "type_id", 1), (loop, "first", -1),
    ])


def examples(folder):
    def word(n):
        return f"S.Good{{S.Word{{{n}n}}}}"

    def alias(kind, count, flags=0, storage=0):
        widths = [19, 19, 8, 8, 32, 64, 64, 32, 16, 8, 19, 19]
        rows = [f"[0n,0n,{w}n]" for w in widths]
        rows.append(f"[{kind}n,0n,{count}n,0n,0n,{flags}n,0n,0n,0n,0n,{storage}n]")
        return "[" + ",".join(rows) + "],12n"

    check_examples(folder, [
        ("[],11n", True, word(11)), ("[],12n", False, "S.Fault{}"),
        (alias(3, 8), True, word(2)), (alias(3, 8, 3), True, word(9)),
        (alias(3, 19, 1), True, word(12)), (alias(3, 32, 1, 1), True, word(5)),
        (alias(4, 32), True, word(10)), (alias(4, 16), True, word(11)),
        (alias(7, 32), True, word(12)),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    examples(folder)
    reject_wasm(folder, record, [
        ("builtin cutoff", "420b550d00", "420a550d00"),
        ("float width", "4220520d00", "4210520d00"),
        ("unsigned mask", "420183420051", "420283420051"),
        ("range width", "42047c2103", "42057c2103"),
        ("miss fallback", "200121020c00", "200321020c00"),
    ], goal="enter")
    reject_wasm(folder, record, [
        ("signed loop bound", "20042003590d01", "20042003550d01"),
        ("width mismatch", "29030051450d00", "29030052450d00"),
        ("returned cursor", "200521020c04", "200321020c04"),
    ], goal="stop")
    reject_wasm(folder, record, [("double increment", "42017c2104", "42027c2104")], goal="step")
