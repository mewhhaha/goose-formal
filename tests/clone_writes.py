"""Check both depth guards in the optimized clone writer with BendTT.

Run python3 tests/clone_writes.py PATH with a member receipt, proof
directory or batch module.json from a full -O2 proof.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import reject_wasm


def check(path):
    path = Path(path)
    folder = path if path.is_dir() else path.parent
    batch = folder / "module.json"
    if batch.exists():
        entry, = (r for r in json.loads(batch.read_bytes())["functions"]
                  if r["function"] == "cc_needs_clone")
        folder = folder / f"function-{entry['root']}"
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == "cc_needs_clone"
    assert record["wasm"]["optimization"] == 2
    # As in clone_layout.mjs, replace i64.ne with i64.eq independently
    # at the two branches around tag preparation and memo publication.
    # ClonePublish.guarded proves both branches for arbitrary depth.
    reject_wasm(folder, record, [
        ("cache a depth-limited child result",
         "20 02 42 00 52 0d 00 02 40 02 40 20 06",
         "20 02 42 00 51 0d 00 02 40 02 40 20 06"),
        ("cache a non-root image result",
         "20 02 42 00 52 0d 00 20 00 21 04",
         "20 02 42 00 51 0d 00 20 00 21 04"),
    ], goal="ClonePublish.guarded", isolated=True)


if __name__ == "__main__":
    check(sys.argv[1])
