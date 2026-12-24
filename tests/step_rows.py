"""Prove, run and change functions that replace a whole row of a table."""
import json
from pathlib import Path
import subprocess

from changes import reject_wasm

ROOT = Path(__file__).resolve().parents[1]
WASM = {
    "exchange": [
        ("copy from another record", "200121042003100e", "200021042003100e"),
        ("save the key in another field", "20053703002000100e", "20053703082000100e"),
        ("copy to the start of the table", "2006a7410d6c6a2103", "2006a741006c6a2103")],
    "restart": [
        ("clear the flag of the row", "41013a000c", "41003a000c"),
        ("store another number", "4100360208", "4101360208"),
        ("clear the flag", "41012105", "41002105"),
        ("test nothing", "2d0000450d000c01", "2d0000450d000c00")],
}


def verify():
    source = ROOT / "examples/step_rows"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "rows.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    rows = json.loads(module.read_bytes())["functions"]
    assert len(rows) == len(WASM)
    for row in rows:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        reject_wasm(folder, receipt, WASM[receipt["function"]], "ran")


if __name__ == "__main__":
    verify()
