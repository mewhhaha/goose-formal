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


def modulo(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    rem, = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 25]
    reject_ir(ir, root, [
        (rem, "integer", 24),
        (rem, "aux", 9),
        (nodes[rem["left"]], "coerced_type", 9),
        (nodes[rem["right"]], "type_id", 9),
    ])
    if record["function"] == "remainder":
        cases = [
            ("guard on dividend", "2003500440", "2004500440"),
            ("reversed operands", "2004200381", "2003200481"),
            ("division", "2004200381", "200420037f"),
            ("negative residue", "2204420053", "2204420055"),
            ("divisor sign", "2003420053", "2003420055"),
            ("absolute divisor", "420020037d", "420020037c"),
            ("subtract correction", "20030b7c", "20030b7d"),
        ]
    else:
        d = "0a" if record["function"] == "decimal" else "1a"
        cases = [
            ("wrong modulus", f"42{d}81", "420b81"),
            ("wrong correction", f"42{d}7c", "420b7c"),
            ("wrong select", "4200591b", "4200531b"),
        ]
    reject_wasm(folder, record, cases, isolated=True)


def unsigned(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    name = record["function"]
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    operations = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] in (24, 25)]
    assert len(operations) == (2 if name == "repeated_digit" else 1)
    for op in operations:
        wrong = 9 if op["type_id"] == 5 else 5
        reject_ir(ir, root, [
            (op, "aux", wrong),
            (op, "integer", 49 - op["integer"]),
            (nodes[op["left"]], "coerced_type", wrong),
            (nodes[op["right"]], "type_id", wrong),
        ])
    if name in ("ratio", "residue"):
        cases = [
            ("guard on dividend", "2003500440", "2004500440"),
            ("reversed operands", "20042003", "20032004"),
        ]
        for n in operations:
            cases.append(("unsigned operator", "0380", "0382") if n["integer"] == 24
                         else ("unsigned operator", "0382", "0380"))
    else:
        cases = []
        if name not in ("tens", "units"):
            cases += [
                ("lower guard", "420a530d00", "420a550d00"),
                ("upper guard", "42e400590d00", "42e500590d00"),
            ]
        for n in operations:
            opcode = "80" if n["integer"] == 24 else "82"
            cases.append(("divisor", f"420a{opcode}", f"420b{opcode}"))
    reject_wasm(folder, record, cases, isolated=True)
