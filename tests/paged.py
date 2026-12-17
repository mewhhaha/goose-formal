"""Exercise the compiler's page calculations and both signed slice loads."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import reject_wasm
from trusted import capture


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    capture.replay_rows(folder)
    assert {"lookup", "domain"} <= record["claims"].keys()
    assert {"translation", "preservation", "total", "satisfiable",
            "execution", "compiled", "certified"} <= record["checks"].keys()
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reject_wasm(folder, record, [
        ("shift by nine", "420a87", "420987"),
        ("clear bit zero", "42ff0783", "42fe0783"),
        ("subtract the slot", "837c2204", "837d2204"),
        ("zero-extend directory", "280200ac2104", "280200ad2104"),
        ("zero-extend payload", "280200ac2103", "280200ad2103"),
        ("read the directory twice", "20012105", "20002105"),
    ])


if __name__ == "__main__":
    check(Path(sys.argv[1]))
