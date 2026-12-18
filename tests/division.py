"""Cross-check checked division and the code around the Wasm traps."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm


def reject_handler(folder):
    # The two aborts both produce Trap. Only the encoding theorem
    # distinguishes a switch of the handler when the bytes stay fixed.
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        prefix, sep, _ = path.read_text().partition("law linkage:")
        assert sep
        first, second = re.findall(r"W\.Abort\{W\.Groups\{\d+n, \d+n\}\}", prefix)
        assert first != second
        path.write_text(prefix.replace(first, second))
        run = subprocess.run(["bend", path.name, "--verdict"], capture_output=True, cwd=case, text=True)
        if run.returncode == 0 or "Location: encoding\n" not in run.stdout + run.stderr:
            raise AssertionError(f"unexpected handler verdict: {(run.stdout + run.stderr)[-470:]}")
    print("Bend rejected a changed division handler against the original bytes")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    divide, = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 24]
    reject_ir(ir, root, [
        (divide, "integer", 23),
        (divide, "aux", 4),
        (nodes[divide["left"]], "coerced_type", 4),
        (nodes[divide["right"]], "type_id", 9),
    ])
    cases = [
        ("divisor guard", "2003500440", "2003a70440"),
        ("overflow guard", "427f51710440", "427f52710440"),
        ("guard conjunction", "7f51710440", "7f51720440"),
        ("divide dividend by itself", "200420037f", "200420047f"),
        ("multiply instead", "200420037f", "200420037e"),
    ]
    if record["function"] == "check_align":
        cases.extend([
            ("early return", "4201550d00", "4201550c00"),
            ("rounding numerator", "7c42017d", "7c42027d"),
            ("final scale", "037f20017e", "037f20007e"),
        ])
    reject_wasm(folder, record, cases, isolated=True)
    reject_handler(folder)
