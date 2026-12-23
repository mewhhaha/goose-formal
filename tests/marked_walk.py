"""Prove the marked walk example, then reject changes to its rows, bindings and code."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from table_roles import reject_bindings

ROOT = Path(__file__).resolve().parents[1]
CHANGES = {
    "put": [("write the key", "41086a", "41006a")],
    "mark": [("store another mark", "42012105", "42022105")],
    "mark_chain": [
        ("store another mark", "42012107", "42022107"),
        ("mark the key", "41086a2104", "41006a2104"),
        ("compare another width", "2008420151", "2008420051"),
        ("skip the hit", "2003450d00", "2003450d01"),
        ("wrong answer at a hit", "410021020c03", "410121020c03"),
        ("follow the key", "41086a29030021060c00", "41006a29030021060c00"),
        ("lose the back edge", "21060c000b0b", "21060c010b0b"),
    ],
}


def reject_rows(folder):
    """Break the order of mark, test and link, or the receiver each one uses."""
    ir, root, captured = checked_rows(folder)
    entry = captured.evidence["functions"][0]
    assert entry["walk"] == [0, 0] and "receiver_walk" in entry
    nodes = ir["nodes"]
    loop = nodes[entry["receiver_walk"]["loop"]]
    guard = nodes[nodes[loop["right"]]["first"]]
    step = nodes[guard["next"]]
    call, link = nodes[guard["left"]], nodes[step["right"]]
    receiver = nodes[call["first"]]
    cursor = nodes[receiver["next"]]
    index = nodes[link["left"]]
    table = nodes[nodes[index["left"]]["left"]]
    reject_ir(ir, root, [
        (guard, "next", -1),  # no step
        (step, "next", guard["id"]),
        (step, "integer", 37),
        (receiver, "symbol", cursor["symbol"]),
        (cursor, "type_id", receiver["type_id"]),
        (nodes[step["left"]], "symbol", receiver["symbol"]),
        (nodes[index["right"]], "symbol", receiver["symbol"]),
        (table, "type_id", link["type_id"]),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    if name == "mark_chain":
        reject_rows(folder)
        reject_bindings(folder, record)
    subprocess.run(["node", ROOT / "tests/marked_walk.mjs", folder], check=True)
    reject_wasm(folder, record, CHANGES[name], "simulate" if name == "mark_chain" else "Target.execution")


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/receiver_walk"
    output = subprocess.check_output(
        [cli, "batch", source / "walk.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")


if __name__ == "__main__":
    verify()
