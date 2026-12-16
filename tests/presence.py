"""Reject narrowing without the right control edge and immutable binding."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import frontend, presence

source = Path(__file__).resolve().with_suffix(".goose")
compiler = os.environ.get("GOOSEW", ROOT.parent / "goose-to-wasm/build/bin/goosew")
original = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))


def check(ir):
    result = {}
    frontend.check(json.dumps(ir).encode(), None, projections={"presence": (presence, result)})
    return result


result = check(original)
assert len(result["uses"]) == 6
edges = {original["tokens"][original["nodes"][owner]["token"]]["text"]: edge
         for owner, _, _, edge, _ in result["uses"].values()}


def reject(name, reason, change):
    ir = deepcopy(original)
    nodes = ir["nodes"]
    change(nodes, nodes[edges[name]])
    try:
        check(ir)
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(name)


def swap(nodes, branch):
    branch["right"], branch["third"] = branch["third"], branch["right"]


reject("fourth", "missing non-null path", swap)
reject("third", "expected ||", lambda ns, n: n.update(integer=53))
reject("first", "expected &&", lambda ns, n: ns[n["left"]].update(integer=52))
reject("second", "missing non-null path", lambda ns, n: ns[ns[n["left"]]["right"]].update(integer=37))
reject("local", "missing non-null path", lambda ns, n: ns[ns[n["right"]]["first"]].update(symbol=-1))

with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    code = (ROOT / "src/Presence.bend").read_text()
    altered = code.replace("case 0n: Bool.not(positive)", "case 0n: positive")
    assert code != altered
    (folder/"Presence.bend").write_text(altered)
    verdict = subprocess.run(["bend", "Presence.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
    if not verdict.returncode or "Location: prove" not in verdict.stdout + verdict.stderr:
        raise AssertionError(verdict)
print("Rejected a swapped arm, three altered guards, an incorrect return and a reversed null test.")
