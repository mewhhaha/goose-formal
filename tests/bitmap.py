"""Check the three linked lifetime scans from the compiler proof plan."""
import argparse
import json
from pathlib import Path
import subprocess

import bitmap_capture
import bitmap_conditions
import bitmap_loads
import bitmap_runtime

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "gooxedo"
SCANS = tuple(bitmap_capture.PAIRS)


def batch(tree):
    only = [flag for name in SCANS for flag in ("--only", name)]
    cmd = [CLI, "batch", tree / "main.goose", ROOT / "examples/compiler.json", *only,
           "--coverage", tree, "--wasm", "-O2", "--check-group"]
    output = subprocess.check_output(cmd, text=True)
    print(output, end="", flush=True)
    return Path(output.splitlines()[-1])


def check_member(folder, name):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == name and "next_cell" in record["claims"]
    assert {"translation", "preservation", "total", "satisfiable", "execution", "compiled", "certified"} <= record["checks"].keys()
    assert record["wasm"]["empty_channels"] and record["wasm"]["optimization"] == 2
    bitmap_capture.check_member(folder, name)
    bitmap_conditions.check_member(folder, name)
    bitmap_loads.check_member(folder, name)
    print(name, "passed source, IR, bitmap contract and changed-load checks", flush=True)


def check(path):
    module = path / "module.json" if path.is_dir() else path
    subprocess.run([CLI, "replay", module, "--require-current", "--check-group"], check=True)
    members = json.loads(module.read_bytes())["functions"]
    bitmap_runtime.check(module)
    for name in SCANS:
        entry, = (f for f in members if f["function"] == name)
        check_member(module.parent / f"function-{entry['root']}", name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--selfhost", type=Path, help="build and replay the pinned compiler scans")
    choice.add_argument("--module", type=Path, help="replay an existing module archive")
    args = parser.parse_args()
    check(args.module or batch(args.selfhost))
