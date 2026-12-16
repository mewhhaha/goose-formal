"""Wrong grouping and type-correct substitutions in the precedence lookup."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import precedence
from trusted.layout import layout
from trusted.kernel import digest

binary = Path(sys.argv[1]).with_name("Module.wasm").read_bytes()
path = Path(sys.argv[2])
report = json.loads(path.read_bytes())
assert digest(binary) == report["wasm_sha256"]
body = report["body"]
start, end = body["instruction_offset"], body["end_offset"]
for old, new, reject in [
    (b"\x42\x35\x57", b"\x42\x35\x53", "LeS64"),
    (b"\x42\x13\x7d", b"\x42\x12\x7d", "I64:19"),
    (b"\x57\x0d\x01", b"\x57\x0d\x00", "BrIf:1"),
]:
    code = binary[start:end]
    assert code.count(old) == 1
    modified = binary[:start] + code.replace(old, new) + binary[end:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=modified, check=True)
    try:
        precedence.machine(layout(modified), body["function_index"])
    except ValueError as exc:
        if reject not in str(exc):
            raise
    else:
        raise AssertionError(f"accepted wrong instruction for {reject}")

with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    for name in precedence.LIBRARIES:
        (work / name).write_bytes((path.parent / name).read_bytes())
    # Equal priority on the right would group a-b-c as a-(b-c).
    for shapes, name in [([([9], [9]), (True, 9, 9)], "edge1"), ([([9], [8])], "dispatch")]:
        (work / "Verify.bend").write_text(precedence.proofs(shapes))
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=work, capture_output=True, text=True)
        if not result.returncode or f"Location: {name}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected changed range, subtraction, branch depth, associativity and table data.")
