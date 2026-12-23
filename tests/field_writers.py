"""Reject changed instructions in the writers that append through CcBody.out.

Every case is still a valid module. It gives other output in Node, and the
proof must fail at the named lemma.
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

# Every append and every call loads the output field like this.
OUT = "200041e40110fd17410410fd17410410fd17280200"

# Label, original bytes and changed bytes, by the lemma that must fail.
CHANGES = {
    "cc_region_argument": {
        "BACKEND.ran": [
            ("output field", "2802002102", "2802042102"),
            ("literal address", "42c3bf8580f000", "42c4bf8580f000"),
            ("literal length", "42c3bf8580f000", "42c3bf8580e000"),
            ("copy count", "2003fc0a0000", "2004fc0a0000"),
            ("stored end", "20052007360200", "20052006360200"),
            ("stored length", "20022004360204", "20022003360204"),
            ("number", "2001109514", "2009109514"),
        ],
    },
    "cc_restore": {
        "BACKEND.ran": [
            ("live field", "0240200041e40110fd17412a", "0240200041e40110fd17412b"),
            ("live test", "2001550d00", "2001590d00"),
            ("first literal", "42f1bf8580", "42f2bf8580"),
            ("mark", "2001109514" + OUT + "2102428ac0", "2009109514" + OUT + "2102428ac0"),
            ("difference", "20017d109514", "20017c109514"),
        ],
    },
    "cc_emit_local_field_store": {
        "BACKEND.member_ran": [
            ("packed test", "41ff0171", "41fe0171"),
            ("object", "450d00" + OUT + "21072001210e2002210f", "450d00" + OUT + "21072001210e2004210f"),
            ("field", "210e2004210f", "210e2005210f"),
            ("value name", "42c2c48580", "42c3c48580"),
        ],
        "BACKEND.copied_ran": [
            ("offset test", "20054200570d00", "20054200530d00"),
            ("offset", "2005109514", "2006109514"),
            ("copy text", "42b8af8680", "42b9af8680"),
            ("size text", "42d0af8680", "42d1af8680"),
        ],
    },
}
CASES = tuple(CHANGES)


def outputs(name, folder, target):
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for cases in CHANGES[name].values():
        for label, old, new in cases:
            assert body.count(bytes.fromhex(old)) == 1, label
            changes.append((label, body.index(bytes.fromhex(old)), new))
    subprocess.run(["node", HERE / "field_writers.mjs", name, str(index), str(start), json.dumps(changes)],
                   input=data, check=True)


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    outputs(name, folder, record["wasm"])
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        list(pool.map(lambda item: reject_wasm(folder, record, item[1], goal=item[0], isolated=True),
                      CHANGES[name].items()))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
