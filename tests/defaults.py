"""Run, replay and challenge omitted arguments on the compiler's real bodies."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import syntax

ROOT = Path(__file__).resolve().parents[1]
CHANGES = {
    "absent": [("return zero", "0240427f21", "0240420021")],
    "override": [("select original", "0240200421", "0240200021")],
    "key_width": [("mismatched length", "8851", "8852")],
    "small": [("change default test", "410346", "410446"),
              ("invert equality", "410346", "410347")],
    "ordinary": [("wrong inlined decision", "047f4101", "047f4100")],
    "bounded": [("swap left sense", "4102200048", "410220004a"),
                ("include upper endpoint", "41ac0248", "41ac024c")],
    "after": [("exclude endpoint", "41ac0220004c", "41ac02200048")],
}


def check(directory):
    receipt = json.loads((directory / "receipt.json").read_bytes())
    name = receipt["function"]
    subprocess.run(["node", ROOT / "tests/wasm.mjs", directory], check=True)
    evidence = json.loads((directory / "capture.json").read_bytes())
    rows = json.loads((directory / "CheckedRows.json").read_bytes())
    sources = {int(i): text.encode() for i, text in json.loads((directory / "Sources.json").read_bytes()).items()}
    target = receipt["wasm"]
    syntax.check_syntax(evidence, rows, sources, target)
    ir, root, _ = checked_rows(directory)
    nodes = evidence["nodes"]
    declarations = [n for n in nodes if n["type_id"] == -1 and n["kind"] in (12, 14, 15, 18)]
    malformed, changed = [], []
    for decl in declarations:
        malformed.append((ir["nodes"][decl["id"]], "integer", decl["integer"] + 1))
        for actual in nodes:
            if actual["token"] == decl["token"] and actual["id"] != decl["id"]:
                changed.extend([(actual, "integer", actual["integer"] + 1),
                                (actual, "type_id", -1), (actual, "token", ir["nodes"][root]["token"])])
    if malformed:
        reject_ir(ir, root, malformed)
    if name == "override":
        # Substitute one supplied value for the other at the same arity.
        x, y = [n for n in nodes if n["kind"] == 17 and n["type_id"] == 5 and n["next"] != -1]
        changed.extend([(x, "token", y["token"]), (y, "token", x["token"])])
    for node, key, wrong in changed:
        before = node[key]
        assert before != wrong
        node[key] = wrong
        try:
            syntax.check_syntax(evidence, rows, sources, target)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a changed argument at {name} {node['id']}.{key}")
        finally:
            node[key] = before
    if changed:
        print(name, "rejected", len(changed), "changes to supplied or copied arguments")
    if name in CHANGES:
        goal = "Target.execution" if name in ("small", "bounded") else "execution"
        reject_wasm(directory, receipt, CHANGES[name], goal)


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/defaults"
    output = subprocess.check_output(
        [cli, "batch", source / "defaults.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")
