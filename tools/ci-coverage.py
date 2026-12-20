"""Check the full replay against both the current plan and the base revision."""

import json
from pathlib import Path
import sys


def names(path):
    return {item["function"] for item in json.loads(path.read_bytes())}


def check(report, manifest, base):
    if not report["self_compile"] or len(report["programs"]) != 5:
        raise ValueError("expected a self-build and five complete program checks")
    if manifest["replay"] != "full" or report["self_compile"]["ir_sha256"] != manifest["ir_sha256"]:
        raise ValueError("expected full replay of this compiler build")
    planned = names(Path("examples/compiler.json"))
    replayed = {row["function"] for row in manifest["functions"] if row["replayed"]}
    if replayed != planned or replayed != set(report["functions"]):
        raise ValueError("compiler report, replay and current plan disagree")
    missing = names(base) - replayed
    if missing:
        raise ValueError(f"lost compiler coverage from the base revision: {sorted(missing)}")
    print(f"Full replay preserved the base plan and checked all {len(replayed)} planned bodies.")


if __name__ == "__main__":
    report, manifest, base = map(Path, sys.argv[1:])
    check(json.loads(report.read_bytes()), json.loads(manifest.read_bytes()), base)
