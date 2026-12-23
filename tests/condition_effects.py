"""Prove a query in a condition that updates one record before a branch writes another."""
import copy
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel

ROOT = Path(__file__).resolve().parents[1]
WASM = [
    ("store another mark", "4201210620041010", "4202210620041010"),
    ("mark the key", "41086a2104420121", "41006a2104420121"),
    ("compare another width", "200742015121", "200742005121"),
    ("lose the early return", "3703000c010b", "3703000c000b"),
    ("write the other field on a hit", "41086a2103420121062003", "41006a2103420121062003"),
    ("read the key after the mark", "41086a2903002106200310", "41006a2903002106200310"),
]


def sources(folder):
    ir, root, body = checked_rows(folder)
    assert body.stores == [0, 1] and body.revision is None and body.receiver is None
    nodes = ir["nodes"]
    program = nodes[nodes[root]["first"]]
    other = nodes[program["next"]]
    branch = nodes[nodes[nodes[root]["right"]]["first"]]
    query = nodes[branch["left"]]
    receiver = nodes[query["first"]]
    key = nodes[receiver["next"]]
    stored, = [n for n in nodes.values() if n["kind"] == 36 and n["id"] == branch["next"]]
    index = nodes[nodes[stored["right"]]["left"]]
    reject_ir(ir, root, [
        (branch, "left", key["id"]), (query, "type_id", 5), (query, "coerced_type", 1),
        (query, "symbol", key["symbol"]), (receiver, "symbol", other["symbol"]), (receiver, "next", -1),
        (nodes[key["first"]], "symbol", other["symbol"]), (index, "type_id", 5),
    ])
    # A loop next to a write is refused in the callee as well as the root.
    kernel.stored_fields(body.evidence)
    changed = copy.deepcopy(body.evidence)
    rows = {n["id"]: n for n in changed["nodes"]}
    setter = next(f["root"] for f in changed["functions"] if f["function"] == "put")
    rows[rows[setter]["right"]]["kind"] = 28
    try:
        kernel.stored_fields(changed)
    except ValueError as exc:
        assert "unsupported loop" in str(exc), exc
    else:
        raise AssertionError("accepted a loop in a query that writes")


def verify():
    source = ROOT / "examples/condition_effects"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "enter.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    row, = [r for r in json.loads(module.read_bytes())["functions"] if r["function"] == "enter"]
    check(module.parent / f"function-{row['root']}")


def check(folder):
    sources(folder)
    subprocess.run(["node", ROOT / "tests/condition_effects.mjs", folder], check=True)
    reject_wasm(folder, json.loads((folder / "receipt.json").read_bytes()), WASM)


if __name__ == "__main__":
    verify()
