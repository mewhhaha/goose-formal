"""Reject valid Wasm with a shifted input, destination or wrong index."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import summary
from trusted.layout import layout

receipt = Path(sys.argv[1])
binary = Path(sys.argv[2])
subprocess.run(["node", str(Path(__file__).with_suffix(".mjs")), receipt, binary], check=True)
record = json.loads(receipt.read_bytes())
proof = receipt.parent / "Proof.bendtt"
summary.audit(record["shapes"], proof)
info = record["body"]
start, end = info["instruction_offset"], info["end_offset"]
module = binary.read_bytes()
for old, new in (("412d6a", "412c6a"), ("411c6a", "41186a"), ("200120054220", "200520054220")):
    body = module[start:end]
    assert bytes.fromhex(old) in body
    changed = module[:start] + body.replace(bytes.fromhex(old), bytes.fromhex(new), 1) + module[end:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=changed, check=True)
    try:
        _, paths = summary.machine(layout(changed), info["function_index"], record["sizes"])
        summary.audit([(s, t) for (s, _), t in zip(record["shapes"], paths, strict=True)], proof)
    except ValueError as exc:
        if "wrong summary target path" in str(exc) or "expected Get:1" in str(exc):
            continue
        raise
    raise AssertionError("incorrect multi-field write accepted")
print("Rejected three type-correct mutations of the summary update.")
