"""Check callers of writers whose proofs are written automatically."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm

# Changes of the compiled caller. Its callees stay as compiled.
CASES = {
    "cg_restore_publications": [
        ("write instead of the read", "200110e50e", "200110e60e"), ("another opcode", "2108412421092008", "2108412321092008"),
        ("another operand", "2108410b21092008", "2108410c21092008"), ("a mark of zero ignored", "4200530d00", "4201530d00"),
        ("bytes into the events", "41056a410410fd17", "41006a410410fd17"),
    ],
    "cg_sp_dropnode": [
        ("the inner writer gets the tree", "20002001200310a511", "20002002200310a511"), ("write instead of the read", "200310e50e", "200310e60e"),
        ("another opcode", "4129210d", "4128210d"), ("another offset", "4110210d", "4118210d"),
        ("bytes into the events", "200310e50e200041e90210fd1741056a", "200310e50e200041e90210fd1741006a"),
    ],
}


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    ir, root, body = checked_rows(folder)
    nodes, fields, emission = ir["nodes"], body.projected["fields"], body.emission
    assert emission["procedure"] and not emission["stores"]
    evidence, changes = json.loads((folder / "capture.json").read_bytes()), []
    record = {int(symbol) for symbol, use in evidence["symbols"].items() if use["owner"] == root and use["slot"] == 0}
    # Another field may not take the place of the code that a call writes to.
    for node in nodes.values():
        if node["symbol"] == fields[emission["code"]]:
            owner = node
            while owner["left"] in nodes:
                owner = nodes[owner["left"]]
            if owner["symbol"] not in record:
                continue
            changes += [(node, "symbol", fields[emission["events"]]), (node, "left", -1)]
    assert changes
    reject_ir(ir, root, changes)
    subprocess.run(["node", Path(__file__).with_name("emission_calls.mjs"), folder], check=True)
    reject_wasm(folder, receipt, CASES[receipt["function"]], "same", isolated=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]).resolve())
