"""Assemble disjoint partial Wasm batches for a single full replay."""

import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from trusted import modulecheck


def combine(paths, output):
    batches = [(path.parent, json.loads(path.read_bytes())) for path in paths]
    base, first = batches[0]
    selected = {}
    entries = {}
    for folder, batch in batches:
        if batch["format"] != modulecheck.TREE_FORMAT or not batch["wasm"] or batch["complete"]:
            raise ValueError("expected partial Wasm coverage receipts")
        for key in ("source", "tree", "ir_sha256", "wasm_sha256", "optimization", "flags",
                    "sources_sha256", "extractor_sha256", "goosew", "bend", "bendtt"):
            modulecheck.same(batch[key], first[key], key)
        for entry in batch["functions"]:
            root = entry["root"]
            if type(root) is not int or root < 0 or root in selected:
                raise ValueError(f"invalid or duplicate function root {root}")
            selected[root] = modulecheck.member(folder, root).parent
            entries[root] = entry

    # Reconstruct the inventory and every Wasm binding from one compilation.
    # Compiler statistics can include different timings across identical builds.
    output.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="module-", dir=output))
    for filename in ("Checked.json", "Module.wasm", "Stats.json"):
        shutil.copyfile(base / filename, work / filename)
    for root, source in selected.items():
        shutil.copytree(source, modulecheck.member(work, root).parent)
    rebuilt = modulecheck.inventory(work, True, Path(first["tree"]), complete=False)
    for key in first.keys() - {"functions", "unproved"}:
        modulecheck.same(rebuilt[key], first[key], key)
    modulecheck.same({r["root"]: r for r in rebuilt["functions"]}, entries, "member receipts")
    receipt = work / "module.json"
    receipt.write_text(json.dumps(rebuilt, indent=2, ensure_ascii=False) + "\n")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("additions", type=Path, nargs="+")
    parser.add_argument("--output", type=Path, default=Path("build"))
    args = parser.parse_args()
    print(combine([args.base, *args.additions], args.output.resolve()))
