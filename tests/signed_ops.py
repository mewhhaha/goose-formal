"""Check source bindings and both Wasm paths of a signed opcode writer."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, cap = checked_rows(folder)
    nodes = ir["nodes"]
    block, = cap.writer["scratch_blocks"]
    local = nodes[nodes[block]["first"]]
    init = nodes[local["right"]]
    store = nodes[local["next"]]
    index = nodes[store["left"]]
    pos = nodes[store["next"]]
    call = nodes[pos["next"]]
    borrow = nodes[nodes[call["first"]]["next"]]
    append = nodes[call["next"]]
    part = nodes[nodes[append["first"]]["next"]]
    reject_ir(ir, root, [
        (nodes[init["first"]], "integer", 1),
        (nodes[init["right"]], "integer", 10),
        (nodes[index["right"]], "integer", 1),
        (nodes[pos["right"]], "integer", 0),
        (nodes[borrow["left"]], "symbol", local["symbol"]),
        (borrow, "integer", 23),
        (part, "right", index["right"]),
        (part, "third", pos["right"]),
    ])
    reject_wasm(folder, record, [
        ("lower threshold", "428040530d00", "428140530d00"),
        ("upper threshold", "4280c000590d00", "4281c000590d00"),
        ("fast opcode order", "20093a0000200d", "200a3a0000200d"),
        ("scratch index", "20073a00002005", "20073a00012005"),
        ("cursor initializer", "4201210f2006", "4202210f2006"),
        ("continuation bit", "201042ff008342800184", "201042ff008342810184"),
        ("last cursor increment", "42017c210f", "42027c210f"),
        ("copied length", "200fa72004fc0a", "200fa72005fc0a"),
    ], goal="matched")
