"""Change executable compiler instructions while keeping their Bend encoding valid."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture
from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from trusted.modulecheck import member

RECORD = [
    ("guard field", "41046a410110", "41056a410110"),
    ("offset from another array", "41056a410410", "41096a410410"),
    ("operand from opcode", "2002a72107", "2001a72107"),
    ("opcode from operand", "2001a741ff01", "2002a741ff01"),
    ("field overlap", "200541086a", "200541076a"),
    ("short row", "4109fc0a0000", "4108fc0a0000"),
    ("stale pool cursor", "20072009360200", "20072008360200"),
    ("wrong length store", "20042006360204", "20042006360200"),
    ("stack restore", "200324000b", "200424000b"),
]

CONTROL = [
    ("code points to locals", "41056a410410fd17410410fd1728020021032001",
     "41096a410410fd17410410fd1728020021032001"),
    ("lost opcode bit", "42ff0183a7", "42fe0183a7"),
    ("short event copy", "4109fc0a0000", "4108fc0a0000"),
    ("stale byte cursor", "20062008360200", "20062007360200"),
    ("wrong code length", "20032005360204", "20032005360200"),
]

def access(opcode, other):
    return [
        ("parameter boundary", "29030059450d00", "29030055450d00"),
        ("event opcode", f"41{opcode}21092005", f"41{other}21092005"),
        ("two-byte threshold", "428080015a0d00", "428180015a0d00"),
        ("slow path opcode", f"41{opcode}2104200328", f"41{other}2104200328"),
    ]


def allocate(opcode, other):
    return [
        ("event operand is type", "2004a7210e", "2001a7210e"),
        ("slow path opcode", f"41{opcode}2109200828", f"41{other}2109200828"),
        ("return input type", "200321020c000b2007", "200121020c000b2007"),
        ("different event copy base", "200a410910fd174109fc0a", "2007410910fd174109fc0a"),
    ]


CASES = {"cg_record": RECORD, "cg_control": CONTROL,
         "cg_get": access("20", "21"), "cg_set": access("21", "20"),
         "cg_save": allocate("21", "22"), "cg_tee": allocate("22", "21")}


def check_source(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    if original.emission:
        body = list(capture.chain(capture.ReadTable(nodes), nodes[nodes[root]["right"]]["first"]))
        saved = original.emission["allocates"]
        event, code = body[1:3] if saved else body
        receiver = nodes[code["first"]]
        changes = [(receiver, "symbol", original.projected["fields"][original.emission["events"]]),
                   (code, "captures", 0), (code, "next", code["first"])]
        # These two are valid programs, which the general rule can read.
        others = []
        if saved:
            others.append((nodes[body[-1]["first"]], "symbol", nodes[nodes[nodes[root]["first"]]["next"]]["symbol"]))
        elif event["kind"] == 27:
            others.append((event, "third", event["right"]))
        tell_apart(ir, root, original, others)
    else:
        parts = [n for n in nodes.values() if n["kind"] == 48]
        start, operand, opcode = sorted(parts, key=lambda n: nodes[n["symbol"]]["integer"])
        branch, = [n for n in nodes.values() if n["kind"] == 27]
        changes = [(opcode, "symbol", operand["symbol"]), (nodes[operand["symbol"]], "integer", 0),
                   (nodes[start["right"]], "flags", 512)]
        # A valid program, which the general rule can read.
        tell_apart(ir, root, original, [(branch, "third", branch["right"])])
    reject_ir(ir, root, changes)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "preservation", "total", "satisfiable", "execution",
            "compiled", "certified"} <= record["checks"].keys()
    capture.replay_rows(folder)
    subprocess.run(["node", ROOT / "tests/events.mjs", folder], check=True)
    check_source(folder)
    if record["wasm"]["optimization"] == 2:
        goal = "Target.execution" if record["function"] in ("cg_record", "cg_control") else "program"
        reject_wasm(folder, record, CASES[record["function"]], goal)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    receipt = json.loads(path.read_bytes())
    if "functions" in receipt:
        events = [entry for entry in receipt["functions"] if entry["function"] in CASES]
        assert events
        for entry in events:
            check(member(path.parent, entry["root"]).parent)
    else:
        check(path.parent)
