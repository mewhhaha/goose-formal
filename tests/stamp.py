"""Check the real table store, then mutate its instructions and path."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted.layout import layout
from trusted import stamp

path = Path(sys.argv[1])
binary = (path.parent / "Module.wasm").read_bytes()
subprocess.run(["node", str(Path(__file__).with_suffix(".mjs")), path], check=True)
target = Path(json.loads(path.read_bytes())["stamp"])
record = json.loads(target.read_bytes())
stamp.audit(record["shapes"], target.parent / "Proof.bendtt")
info = record["body"]
start, end = info["instruction_offset"], info["end_offset"]
for original, change_to, reject in [
    ("4103746a", "4102746a", "I32:3"),     # wrong stamp stride
    ("370300", "370308", "Store64:0"),     # writes the following row
    ("4196026a", "4197026a", None),        # shifted activation field
    ("107e2000", "107c2000", "Mul64"),     # change multiplication to addition
]:
    old, new = bytes.fromhex(original), bytes.fromhex(change_to)
    body = binary[start:end]
    assert body.count(old) == 1
    modified = binary[:start] + body.replace(old, new) + binary[end:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=modified, check=True)
    try:
        _, shapes = stamp.machine(layout(modified), info["function_index"], record["size"])
    except ValueError as exc:
        if reject and reject in str(exc):
            continue
        raise
    assert reject is None
    changed = [[src, dst] for (src, _), dst in zip(record["shapes"], shapes, strict=True)]
    try:
        stamp.audit(changed, target.parent / "Proof.bendtt")
    except ValueError as exc:
        if "wrong stamp target path" in str(exc):
            continue
        raise
    raise AssertionError("incorrect table operation accepted")
print("Rejected four type-correct mutations of the compiler's table store.")
