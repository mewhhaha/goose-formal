"""Cross-check checked division and the code around the Wasm traps."""
from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, syntax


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


def digit(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    name = record["function"]
    ir, root, _ = checked_rows(folder)
    literals = [n for n in ir["nodes"].values() if n["kind"] == 12 and n["type_id"] == 5]
    assert any(n["integer"] == 10 for n in literals)
    reject_ir(ir, root, [(n, "integer", n["integer"] + 1) for n in literals])
    if name == "ascii_single":
        cases = [("lower bound", "420053", "420153"), ("upper bound", "420a59", "420b59")]
    else:
        cases = [("lower bound", "420a53", "420953"), ("upper bound", "42e40059", "42e50059")]
    if name in ("ascii_tens", "digit_sum"):
        cases.append(("quotient divisor", "420a80", "420b80"))
    if name in ("ascii_units", "digit_sum"):
        cases.append(("remainder divisor", "420a82", "420b82"))
    if name != "digit_sum":
        cases += [("ASCII offset", "42302003", "42312003"),
                  ("fallback byte", "41002101", "41012101")]
    reject_wasm(folder, record, cases, isolated=True)


def product_guard(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    divisions = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 24]
    assert len(divisions) == 4
    reject_ir(ir, root, [(node, "integer", 25) for node in divisions]
              + [(nodes[node["right"]], "coerced_type", 9) for node in divisions])

    # Zero is a well-typed numerator. The independent parse of the
    # archived source is what detects replacing either endpoint by zero.
    sources = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}

    def check_source(captured):
        syntax.check_syntax(captured.evidence, captured.checked_rows, sources, record["wasm"])

    check_source(capture.capture_root(ir, root))
    zero = next(t["id"] for t in ir["tokens"].values() if t["kind"] == 2 and t["text"] == "0")
    for node in divisions:
        stale = deepcopy(ir)
        stale["nodes"][node["left"]]["integer"] = 0
        try:
            capture.capture_root(stale, root)
        except ValueError as exc:
            assert str(exc).startswith("IR capture: signed integer differs from its token"), exc
        else:
            raise AssertionError("captured zero with a stale quotient limit token")

        # Use a real zero with its original source coordinates. A folded
        # minimum points at the minus sign, not a numeric token.
        changed = deepcopy(ir)
        changed["nodes"][node["left"]].update(integer=0, token=zero)
        captured = capture.capture_root(changed, root)
        try:
            check_source(captured)
        except ValueError as exc:
            if "opt_mul_safe differs from checked syntax" not in str(exc):
                raise
        else:
            raise AssertionError("changed quotient limit matched the original source")
    print("Rejected four altered limits against the compiler source")

    minimum, maximum = "42" + "80" * 9 + "7f", "42" + "ff" * 9 + "00"
    reject_wasm(folder, record, [
        ("zero guard", "20004200510d", "20004200520d"),
        ("second zero guard", "20014200520d", "20014200510d"),
        ("first sentinel", "2000427f520d", "2000427f510d"),
        ("second sentinel", "2001427f520d", "2001427f510d"),
        ("minimum product", "2001" + minimum + "52", "2001" + minimum + "51"),
        ("sign split", "20004200570d", "20004200590d"),
        ("upper limit", "570d002000" + maximum, "570d002000" + minimum),
        ("positive threshold", "20047f572102", "20047f532102"),
        ("negative divisor", minimum + "20002104", minimum + "20012104"),
        ("negative limit", minimum + "20012104", maximum + "20012104"),
        ("two negative factors", "7f5921020c00", "7f5521020c00"),
    ], isolated=True)
