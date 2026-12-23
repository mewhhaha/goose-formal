"""Compare the writers that append a name and a number with their Wasm.

Every changed instruction gives other output in Node, and the proof must
fail at the named lemma.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from changes import reject_wasm

# Label, original bytes and changed bytes.
CHANGES = {
    "cc_id": [
        ("copy count", "2009a72004fc0a0000", "2009a72005fc0a0000"),
        ("stored end", "20062008360200", "20062007360200"),
        ("stored length", "20032005360204", "20032004360204"),
        ("number", "200020021095", "200042001095"),
    ],
    "cc_type": [
        ("label address", "429ac4858030", "429bc4858030"),
        ("label length", "429ac4858030", "429ac4858020"),
        ("stored end", "20062008360200", "20062007360200"),
        ("stored length", "20032005360204", "20032004360204"),
        ("number", "2001210a", "4200210a"),
    ],
    "cc_undef": [
        ("directive address", "42a8d38580f000", "42a9d38580f000"),
        ("directive length", "42a8d38580f000", "42a8d38580e000"),
        ("copied name", "2008200aa72005fc0a0000", "2008200aa72006fc0a0000"),
        ("stored length", "20042006360204", "20042005360204"),
        ("number", "2002210b", "4200210b"),
        ("line break", "42fcca818010", "42fdca818010"),
    ],
}
CASES = tuple(CHANGES)


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name, target = record["function"], record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for label, old, new in CHANGES[name]:
        assert body.count(bytes.fromhex(old)) == 1, label
        changes.append((label, body.index(bytes.fromhex(old)), new))
    subprocess.run(["node", HERE / "buffer_writers.mjs", name, str(index), str(start), json.dumps(changes)],
                   input=data, check=True)
    jobs = int(os.environ.get("GOOXEDO_JOBS", "1"))
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda i: reject_wasm(folder, record, CHANGES[name][i::jobs], goal="BACKEND.ran", isolated=True),
                      range(min(jobs, len(changes)))))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
