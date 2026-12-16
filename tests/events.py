"""Change executable compiler instructions while keeping their Bend encoding valid."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, wasm
from trusted.layout import Reader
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
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    root = json.loads((folder / "capture.json").read_bytes())["root"]
    nodes = ir["nodes"]
    original = capture.capture_root(ir, root)
    if original.emission:
        body = list(capture.chain(capture.ReadTable(nodes), nodes[nodes[root]["right"]]["first"]))
        saved = original.emission["allocates"]
        event, code = body[1:3] if saved else body
        receiver = nodes[code["first"]]
        changes = [(receiver, "symbol", original.projected["fields"][original.emission["events"]]),
                   (code, "captures", 0), (code, "next", code["first"])]
        if saved:
            changes.append((nodes[body[-1]["first"]], "symbol", nodes[nodes[nodes[root]["first"]]["next"]]["symbol"]))
        elif event["kind"] == 27:
            changes.append((event, "third", event["right"]))
    else:
        parts = [n for n in nodes.values() if n["kind"] == 48]
        start, operand, opcode = sorted(parts, key=lambda n: nodes[n["symbol"]]["integer"])
        branch, = [n for n in nodes.values() if n["kind"] == 27]
        changes = [(branch, "third", branch["right"]), (opcode, "symbol", operand["symbol"]),
                   (nodes[operand["symbol"]], "integer", 0), (nodes[start["right"]], "flags", 512)]
    for node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            capture.capture_root(ir, root)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted changed event source at {node['id']}.{key}")
        node[key] = prior
    print("Rejected", len(changes), "changes to checked event IR")


def reject(folder, record, cases):
    target = record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    start, end = target["instruction_offset"], target["end_offset"]
    body = data[start:end]
    arities = dict(target["calls"])

    def quote(raw):
        return wasm.Body.read(Reader(raw), arities.get, [], wasm.Static(set(), set())).declaration(None)

    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        source = path.read_text()
        original = quote(body)
        assert source.count(original) == 1
        for label, old, new in cases:
            before, after = bytes.fromhex(old), bytes.fromhex(new)
            assert len(before) == len(after) and body.count(before) == 1, label
            altered = body.replace(before, after)
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=data[:start] + altered + data[end:], check=True)
            path.write_text(source.replace(original, quote(altered)))
            run = subprocess.run(["bend", "Verify.bend", "--verdict"], capture_output=True, cwd=case, text=True)
            diagnostic = run.stdout + run.stderr
            goal = "Target.execution" if record["function"] in ("cg_record", "cg_control") else "program"
            if run.returncode == 0 or f"Location: {goal}\n" not in diagnostic:
                raise AssertionError(f"unexpected {label} verdict: {diagnostic[-470:]}")
    print(record["function"], "rejected", len(cases), "type-correct changes during Bend execution")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "preservation", "total", "satisfiable", "execution",
            "compiled", "certified"} <= record["checks"].keys()
    capture.replay_rows(folder)
    subprocess.run(["node", ROOT / "tests/events.mjs", folder], check=True)
    check_source(folder)
    if record["wasm"]["optimization"] == 2:
        reject(folder, record, CASES[record["function"]])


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
