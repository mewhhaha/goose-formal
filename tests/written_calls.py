"""Check callers of writers whose proofs are written automatically."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel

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
    # The last call goes to one of two functions, whose numbers stand in the other record.
    "cg_sp_call_newnode": [
        ("write instead of a read", "2001420010e50e", "2001420010e60e"), ("another operand", "2001420110e50e", "2001420210e50e"),
        ("the unchecked function", "41cc046a", "41f4036a"), ("another limit for short numbers", "20114280015a0d002009210b", "20114281015a0d002009210b"),
        ("bytes into the events", "41056a410410fd17410410fd172802002109", "41006a410410fd17410410fd172802002109"),
    ],
    "cg_sp_call_2": [
        ("write instead of a read", "2001420010e50e", "2001420010e60e"), ("another operand", "2001420110e50e", "2001420210e50e"),
        ("the right operand twice", "2001200210e50e", "2001200310e50e"), ("the unchecked function", "42101a20052115", "42101a20042115"),
        ("bytes into the events", "41056a410410fd17410410fd17280200210d", "41006a410410fd17410410fd17280200210d"),
    ],
    "cg_sp_call_delete": [
        ("write instead of a read", "2001420010e50e", "2001420010e60e"), ("another operand", "2001200310e50e", "2001200410e50e"),
        ("the unchecked function", "41dc046a", "4184046a"), ("another limit for short numbers", "20144280015a0d00200c210e", "20144281015a0d00200c210e"),
        ("bytes into the events", "41056a410410fd17410410fd17280200210c", "41006a410410fd17410410fd17280200210c"),
    ],
}


def written(evidence, target):
    """The audit refuses to take another record for the written one."""
    root = evidence["functions"][0]
    groups = [(0, record["observed"]) for record in capture.projected_records(root)]
    kernel.audit_procedure(evidence, root, root["emission"], groups, target)
    right = {k: v for k, v in root["emission"].items() if k != "written"}
    for effect in [right, *({**right, "written": other} for other in (0, 2, -1, None, True))]:
        try:
            kernel.audit_procedure(evidence, {**root, "emission": effect}, effect, groups, target)
        except ValueError as error:
            assert "emission procedure" in str(error), error
        else:
            raise AssertionError(f"accepted {effect.get('written')} for the written record")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    ir, root, body = checked_rows(folder)
    nodes, fields, emission = ir["nodes"], body.records[body.written]["fields"], body.emission
    assert emission["procedure"] and not emission["stores"]
    evidence, changes = json.loads((folder / "capture.json").read_bytes()), []
    # The written record can stand behind others that are only read.
    place = body.record_positions[body.written] if len(body.records) > 1 else 0
    record = {int(symbol) for symbol, use in evidence["symbols"].items() if use["owner"] == root and use["slot"] == place}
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
    if len(body.records) > 1:
        written(evidence, receipt["wasm"])
    reject_ir(ir, root, changes)
    subprocess.run(["node", Path(__file__).with_name("emission_calls.mjs"), folder], check=True)
    reject_wasm(folder, receipt, CASES[receipt["function"]], "same", isolated=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]).resolve())
