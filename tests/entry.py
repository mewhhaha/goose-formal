"""Reject valid binaries with mislinked selfhost entry points or guards."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import entry
from trusted.kernel import digest
from trusted.layout import layout

path = Path(sys.argv[1])
report = json.loads(path.read_bytes())
binary = Path(sys.argv[2]).read_bytes()
assert digest(binary) == report["wasm_sha256"]
wrapper, startup = report["wrapper"], report["startup"]["body"]
main = wrapper["function_index"]
driver = report["driver"]["function_index"]
entry.machine(layout(binary), main, driver)


def change(body, old, new, reason):
    start, end = body["instruction_offset"], body["end_offset"]
    code = binary[start:end]
    assert len(old) == len(new) and old in code
    changed = binary[:start] + code.replace(old, new, 1) + binary[end:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=changed, check=True)
    try:
        entry.machine(layout(changed), main, driver)
    except ValueError as exc:
        if reason not in str(exc):
            raise
    else:
        raise AssertionError(f"accepted mutation of {reason}")


# Another () -> i64 function, the newline import in place of main,
# a wider activation frame and a different abort with the same ABI.
change(wrapper, bytes([16, driver]), bytes([16, 100]), "main wrapper")
change(startup, bytes([16, main, 11, 32, 0, 36, 0]), bytes([16, 6, 11, 32, 0, 36, 0]), "main call")
change(startup, bytes.fromhex("4188056a"), bytes.fromhex("4189056a"), "expected I32")
change(startup, bytes.fromhex("108218000b"), bytes.fromhex("108518000b"), "conflicting startup helper identity")

with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    for name in entry.LIBRARIES:
        (folder/name).write_bytes((path.parent/name).read_bytes())
    original = (folder/"Entry.bend").read_text()
    [(target, host, code)] = report["shapes"]
    code[3] = 100
    (folder/"Verify.bend").write_text(entry.proofs([(target, host, code)]))
    for file, location in [("Verify", "wrapper"), ("Entry", "status")]:
        if file == "Entry":
            wrong = original.replace("Z.weight(width)", "Z.weight(1n+width)")
            (folder/"Entry.bend").write_text(wrong)
        result = subprocess.run(["bend", f"{file}.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or f"Location: {location}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected four valid Wasm mutations, a wrong driver index and a wrong status width.")
