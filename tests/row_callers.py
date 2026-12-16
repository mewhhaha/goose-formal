"""Recheck the original 29 M1 callers, including the ones still blocked."""
import csv
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from row_push import ROOT, capture, translation
from tools.manifest import diagnose
from trusted.layout import checked_indices, layout


HELPERS = {"new_node", "parse_node", "life_new_set", "cg_local"}
SUPPORTED = {
    "parse_coro_state_field", "check_expansion_fixed", "coro_ident", "coro_frame_field",
    "operation_type", "operation_ident", "operation_integer", "operation_bool",
    "operation_member", "operation_index", "operation_binary", "operation_leaf_binary",
}


def check(compiler, tree, work):
    data = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", tree / "main.goose"])
    ir = json.loads(data)
    sources = {i: Path(p).read_bytes() for i, p in enumerate(ir["sources"])}
    modules = [Path(p).name for p in ir["sources"]]
    with (ROOT / "docs/backlog.csv").open() as source:
        rows = list(csv.DictReader(source))
    helpers = {r["root_id"] for r in rows if r["function"] in HELPERS}
    callers = [r for r in rows if r["blocker_id"] in helpers and r["root_id"] not in helpers]
    assert len(helpers) == 4 and len(callers) == 29

    accepted = {}
    for r in callers:
        name = r["function"]
        root = capture.select(ir, name, module=modules.index(r["file"]))["id"]
        reason, blocker = diagnose(ir, root, sources)
        if reason:
            target = ir["tokens"][ir["nodes"][blocker]["token"]]["text"]
            print(f"{name} stopped at {target} ({reason})")
            assert target not in HELPERS, (name, reason)
        else:
            accepted[name] = root
    assert SUPPORTED <= accepted.keys(), SUPPORTED - accepted.keys()

    # Exercise the actual optimized entry points for the translated set.
    # These examples do not discharge the remaining Wasm proof obligations.
    wasm, stats = work / "Module.wasm", work / "Stats.json"
    subprocess.run([compiler, "--library", "-O2", tree / "main.goose", "--wasm-stats", stats,
                    "-o", wasm], check=True)
    indices = checked_indices(ir, layout(wasm.read_bytes()), json.loads(stats.read_bytes()))
    functions = {name: indices[accepted[name]] for name in sorted(SUPPORTED)}
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), wasm, json.dumps(functions)], check=True)

    args = [arg for name, root in accepted.items() for arg in (name, str(root))]
    models = subprocess.check_output([ROOT / "build/extract", *args], input=data).split(b"\0")
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    for (name, root), model in zip(accepted.items(), models, strict=True):
        print(f"Checking {name}", flush=True)
        translation(work, ir, root, model)
    print(f"Checked translation and arithmetic preservation for {len(accepted)}/{len(callers)} callers.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(sys.argv[1], Path(sys.argv[2]).resolve(), Path(folder))
