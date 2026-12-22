"""Check the optimized region-width stores with BendTT.

Run python3 tests/region_writes.py PATH after a full -O2 proof.
PATH may name its receipt.json, proof directory or batch module.json.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import reject_wasm


def reject_writes(folder, record):
    assert record["function"] == "cc_region_width"
    assert record["wasm"]["optimization"] == 2
    # The type ID and the result are both i64. The changed store still
    # writes an i32 to the right field but takes its value from local 1.
    reject_wasm(folder, record, [
        ("cache the type ID instead of the width", "21 07 20 03 a7 21 08", "21 07 20 01 a7 21 08"),
    ], goal="RegionPublish.width_at", isolated=True)
    # i64.const 1<<20, i32.wrap_i64, i32.or. Keep the immediate length.
    reject_wasm(folder, record, [
        ("publish bit 21 instead of bit 20", "42 80 80 c0 00 a7 72", "42 80 80 80 01 a7 72"),
    ], goal="RegionPublish.flagged", isolated=True)


def check(path):
    folder = path if path.is_dir() else path.parent
    batch = folder / "module.json"
    if batch.exists():
        entry, = (r for r in json.loads(batch.read_bytes())["functions"]
                  if r["function"] == "cc_region_width")
        folder = folder / f"function-{entry['root']}"
    reject_writes(folder, json.loads((folder / "receipt.json").read_bytes()))


if __name__ == "__main__":
    check(Path(sys.argv[1]))
