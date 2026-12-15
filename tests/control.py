"""Recheck selected compiler graphs without cuts and exercise the shared evaluator."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import control


def check(source, failure=None):
    (folder / "Check.bend").write_text(source)
    result = subprocess.run(["bend", "Check.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if failure is None:
        assert not result.returncode and "ALL PROOFS CHECK" in output, output
    else:
        assert result.returncode and failure in output, output


data = json.loads(Path(sys.argv[1]).read_bytes())
graphs = data["graphs"]
assert len(graphs) == 2803 and len(data["recursive"]) == 76
control.audit(data["shapes"], Path(sys.argv[1]).parent / "Proof.bendtt")
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    for name in control.LIBRARIES:
        shutil.copyfile(ROOT / "src" / name, folder / name)
    names = {"parse_expr_list": "parser", "check_logical_apply": "checker", "cg_signature_slot": "emitter"}
    selected = [g for g in graphs.values() if g["name"] in names]
    assert len(selected) == 3
    # Compile entire procedures in one kernel equality as a separate
    # check of the fragment assembly used for the whole tree.
    programs = control.proofs(control.group(selected, limit=100))
    for i, g in enumerate(selected):
        assert len(g["fragments"]) == 1
        _, sites, labels, calls = g["fragments"][0]
        assert sites == labels == list(range(len(g["edges"])))
        assert calls == list(range(len(g["imports"])))
        programs += f"\ndef {names[g['name']]}() -> List<&2,F.Edge>:\n  graph{i}()\n"
    (folder / "Programs.bend").write_text(programs)
    source = (ROOT / "tests" / "control.bend").read_text()
    check(source)
    check(source.replace(",1n+slot]", ",slot]"), "emitter_exit")
    check(source.replace("~recur_next,11n", "~recur_next,10n"), "restored")
    # Redirect a break to the loop header, preserving a valid target PC.
    g = next(g for g in selected if g["name"] == "cg_signature_slot")
    site = next(i for i, (_, tag) in enumerate(g["sites"]) if tag == "Escape")
    loop = next(i for i, (_, tag) in enumerate(g["sites"]) if tag == "Cycle")
    g["edges"][site] = ["Jump", loop]
    check(control.proofs(control.group([g], limit=100)), "linked0")
    # Alias two different external labels while leaving the edges alone.
    g = next(g for g in graphs.values() if g["name"] == "driver_run_session")
    labels = g["fragments"][0][2]
    labels[1] = labels[0]
    try:
        control.reassemble(g, data["shapes"])
    except ValueError as exc:
        assert "scope" in str(exc)
    else:
        raise AssertionError("merged continuations accepted")
print("Checked parser, checker, emitter, mutual calls, invariants, ranking and four rejected mutations.")
