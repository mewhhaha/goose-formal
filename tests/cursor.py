"""Mutation tests for the four-body parse_accept chain."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import cursor
from trusted.layout import layout

receipt = Path(sys.argv[1])
binary = Path(sys.argv[2])
subprocess.run(["node", str(Path(__file__).with_suffix(".mjs")), receipt, binary], check=True)
record = json.loads(receipt.read_bytes())
cursor.audit(record["shapes"], receipt.parent / "Proof.bendtt")
indices = {name: info["function_index"] for name, info in record["bodies"].items()}
module = binary.read_bytes()


def change(name, old, new, reject):
    info = record["bodies"][name]
    start, stop = info["instruction_offset"], info["end_offset"]
    body = module[start:stop]
    assert len(old) == len(new) and old in body
    changed = module[:start] + body.replace(old, new, 1) + module[stop:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=changed, check=True)
    try:
        cursor.machine(layout(changed), indices)
    except ValueError as exc:
        if reject not in str(exc):
            raise
    else:
        raise AssertionError(f"accepted wrong {name} instruction")


change("parse_accept", b"\x51\x0d\x00", b"\x52\x0d\x00", "Eq64")
change("parse_next", b"\x41\x25\x6a", b"\x41\x24\x6a", "I32:37")
change("parse_refresh", b"\x52\x0d\x01", b"\x52\x0d\x00", "BrIf:1")
if record["inline"]:
    change("parse_accept", b"\x41\x1e\x6a", b"\x41\x1d\x6a", "I32:30")
else:
    def call(name):
        i = indices[name]
        assert 128 <= i < 16384
        return bytes([16, (i & 127) | 128, i >> 7])

    # Same signature, different effects. Selecting parse_next on a
    # mismatch would already have consumed a token.
    change("parse_accept", call("parse_kind"), call("parse_next"), "Call:")
print("Rejected four type-correct cursor mutations.")
