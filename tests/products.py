"""Run signed products around the overflow boundary and check their proofs."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm


def change_guard(folder, old, new, goal):
    with tempfile.TemporaryDirectory() as tmp:
        case = Path(tmp)
        for file in folder.glob("*.bend"):
            shutil.copy(file, case)
        path = case / "Requires.bend"
        source = path.read_text()
        assert source.count(old) == 1
        path.write_text(source.replace(old, new))
        run = subprocess.run(["bend", "Verify.bend", "--verdict"], capture_output=True, cwd=case, text=True)
        diagnostic = run.stdout + run.stderr
        if run.returncode == 0 or f"Location: {goal}\n" not in diagnostic:
            raise AssertionError(f"unexpected guard verdict: {diagnostic[-470:]}")
    print("Bend rejected an incorrect product guard")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    product = nodes[nodes[nodes[nodes[root]["right"]]["first"]]["first"]]
    words = nodes[product["left"]]
    call = nodes[product["right"]]
    reject_ir(ir, root, [
        (product, "integer", 21),
        (words, "coerced_type", 4),
        (call, "symbol", words["symbol"]),
    ])
    reject_wasm(folder, record, [
        ("width selector", "2d0000450d00", "2d0000450c00"),
        ("wide stride", "420821020c01", "420421020c01"),
        ("narrow stride", "420421020c00", "420821020c00"),
        ("addition", "20027e2101", "20027c2101"),
    ])
    change_guard(folder, "G.Integer{8n}", "G.Integer{4n}", "accepted")
