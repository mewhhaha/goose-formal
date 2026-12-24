"""Check a loop that calls a recursive query, proved under the limits of its caller."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from branch_walks import check_examples

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "examples/optimizer/has-length-min/conditions.json"


def without(record, part):
    """The loop and the query need every part of the condition."""
    conditions = json.loads(PLAN.read_text())
    parts, rest = [], conditions[0]["requires"]
    while rest[0] == "&&":
        parts.append(rest[1])
        rest = rest[2]
    parts.append(rest)
    assert len(parts) == 4
    del parts[part]
    conditions[0]["requires"] = ["&&", parts[0], ["&&", *parts[1:]]]
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "conditions.json"
        path.write_text(json.dumps(conditions))
        result = subprocess.run([ROOT / "gooxedo", "verify", record["source"], record["function"], "--module", record["module"],
                                 "--auto", "--wasm", "-O2", "--contracts", path], capture_output=True, text=True)
    assert result.returncode and "ALL PROOFS CHECK" not in result.stdout, f"accepted the condition without part {part}"
    return result.stderr[-300:]


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    with ThreadPoolExecutor(2) as pool:
        for part, why in enumerate(pool.map(lambda part: without(record, part), range(4))):
            print(f"Refused the condition without part {part}: {why.strip().splitlines()[-1]}")
