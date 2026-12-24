"""Compare cc_region_call with its Wasm and reject changed instructions."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from changes import reject_wasm

CASES = ("cc_region_call",)
CHANGES = [
    ("reversed test", "4200530d00", "4200590d00"),
    ("known function", "4200530d00", "4201530d00"),
    ("table", "41d2006a", "41ce006a"),
    ("owner field", "413a6a", "412a6a"),
    ("live field", "412a6a", "413a6a"),
    ("callee", "2001210a", "2002210a"),
    ("node", "2002210a", "2001210a"),
    ("next call", "427f210a", "4200210a"),
    ("copied row", "4128fc0a", "4120fc0a"),
    ("stored end", "20072009360200", "20072008360200"),
    ("stored count", "20042006360204", "20042005360204"),
]


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    target, data = record["wasm"], (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for label, old, new in CHANGES:
        assert body.count(bytes.fromhex(old)) == 1, label
        changes.append((label, body.index(bytes.fromhex(old)), new))
    subprocess.run(["node", HERE / "region_call.mjs", str(index), str(start), json.dumps(changes)], input=data, check=True)
    jobs = int(os.environ.get("GOOXEDO_JOBS", "1"))
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda i: reject_wasm(folder, record, CHANGES[i::jobs], isolated=True), range(jobs)))


if __name__ == "__main__":
    check(sys.argv[1])
