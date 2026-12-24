"""Check a row write after a search that passes over rows and tests two orders."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from guard_append import changed_searches
from receiver_queries import compare
from slot_append import changed_receipts

ROOT = Path(__file__).resolve().parents[1]


def source_changes(folder):
    """Change the guard that passes over a row, and the match behind it."""
    ir, root, body = checked_rows(folder)
    nodes, entry = ir["nodes"], body.evidence["functions"][0]
    loop = nodes[entry["row_search"]["loop"]]
    block = nodes[loop["right"]]
    local = nodes[block["first"]]
    over = nodes[local["next"]]
    match = nodes[over["next"]]
    inner = nodes[over["right"]]
    jump = nodes[inner["first"]]
    reject_ir(ir, root, [
        (over, "third", over["right"]), (over, "type_id", 5), (over, "left", local["id"]), (over, "right", match["right"]),
        (inner, "first", -1), (inner, "type_id", 5), (jump, "kind", 34), (jump, "kind", 33), (jump, "symbol", loop["id"] + 1),
        (jump, "next", match["id"]), (jump, "left", local["id"]), (match, "right", over["right"]),
    ])


def models(folder):
    """Change only the model. The translation law must notice each error."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(shutil.copytree(folder, Path(work) / "proof"))
        compare(path)
        model = path / "Model.bend"
        original = model.read_text()
        for label, old, new in [
            ("ignore the order of a relation", "S.invert(v7)", "v7"),
            ("compare one array twice", "S.member(v10, 4n), v2", "S.member(v10, 4n), v5"),
            ("accept a ninth row", "S.word(8n)", "S.word(9n)"),
            ("swap the two flags", "S.member(v10, 6n)", "S.member(v10, 7n)"),
        ]:
            assert original.count(old) == 1, label
            model.write_text(original.replace(old, new))
            run = subprocess.run(["bend", "Compare.bend", "--verdict"], cwd=path, capture_output=True, text=True)
            assert run.returncode and "SOME PROOFS FAIL" in run.stdout + run.stderr, (label, run)
    print("Bend rejected a wrong flag, order and limit")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/length_append.mjs", folder], check=True)
    source_changes(folder)
    changed_receipts(folder, receipt)
    changed_searches(folder, receipt)
    models(folder)
    reject_wasm(folder, receipt, [("start at row 1", "42002113", "42012113"),
                                  ("compare an array with a field", "20012004520d01", "20012005520d01")],
                "LengthRowMachine.open", isolated=True)
    reject_wasm(folder, receipt, [
        ("compare the wrong flag", "200d470d00", "200e470d00"),
        ("turn an ordered relation", "200d0d01", "200e0d01"),
        ("skip a row", "42017c21130c00", "42027c21130c00"),
        ("go on without the next row", "200f240b0c01", "200f240b0c02"),
    ], "LengthRowSearch.advance", isolated=True)
    reject_wasm(folder, receipt, [
        ("limit of 9", "4208530d000c01", "4209530d000c01"),
        ("swap two cells", "20042113200b41", "20052113200b41"),
        ("copy to another row", "2013a72014a7", "2013a72013a7"),
        ("lose the append", "200b200c360204", "200b200b360204"),
    ], "LengthRowMachine.missed", isolated=True)
