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
    if record["function"] in ("life_leaf_offered_in", "life_leaf_offered"):
        cases = [
            ("stamp shift", "4280808080107e", "4280808080087e"),
            ("stamp comparison", "7c5121", "7c5221"),
            ("leaf stride", "4103746a", "4102746a"),
        ]
        if record["function"] == "life_leaf_offered_in":
            test = nodes[nodes[nodes[nodes[root]["right"]]["first"]]["first"]]
            product = nodes[nodes[test["right"]]["left"]]
            reject_ir(ir, root, [
                (nodes[product["left"]], "type_id", 9),
                (nodes[product["right"]], "coerced_type", 4),
            ])
        else:
            cases.extend([
                ("frame stride", "41c0056c", "41c1056c"),
                ("activation column", "4196026a", "4197026a"),
                ("epoch offset", "4190086a", "4191086a"),
                ("activation instead of epoch", "7e20097c51", "7e20087c51"),
            ])
        return reject_wasm(folder, record, cases, isolated=True)
    if record["function"] == "cg_vector_offset":
        local = nodes[nodes[root]["right"]]["first"]
        product = nodes[nodes[local]["right"]]
        reject_ir(ir, root, [
            (product, "integer", 21),
            (nodes[product["left"]], "coerced_type", 4),
            (nodes[product["right"]], "type_id", 9),
        ])
        return reject_wasm(folder, record, [
            ("stride", "200042107e", "200042087e"),
            ("window end", "200342107c", "2003420f7c"),
            ("short final window", "2001570d", "2001550d"),
            ("subtraction", "200142107d", "200142107c"),
        ], isolated=True)
    if record["function"] == "life_assume_hash":
        return reject_wasm(folder, record, [
            ("flag", "420121060b", "420021060b"),
            ("query stride", "200142027e", "200142037e"),
            ("first multiplier", "4295f8a9fa", "4294f8a9fa"),
            ("xor shift", "421d8885", "421c8885"),
            ("result sign", "4201882105", "4201872105"),
        ], isolated=True)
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
