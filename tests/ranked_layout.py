"""Exercise the actual ranked-layout precondition with projected compiler columns."""
import json
from pathlib import Path
import shutil
import subprocess

from closed_terms import ClosedBook
from trusted import contracts, kernel

ROOT = Path(__file__).resolve().parents[1]


def challenge_guards(path, source, body, program):
    def reject(changed, module):
        (path / "Requires.bend").write_text(changed)
        trial = subprocess.run(["bend", "SizeChecked.bend", "--check-only"], cwd=path, text=True,
                               capture_output=True, timeout=60)
        output = trial.stdout + trial.stderr
        assert trial.returncode and f"{module}.bend" in output and "Location: split\n" in output, output[-600:]

    try:
        # Keep each guard well-typed. Change the actual captured rule
        # and re-render, rather than editing the compiled assertion.
        for rule in ("cc_memo_get2", "cc_memo_set2", "cc_memo_prepare", "root_struct_type"):
            cases = json.loads(source)
            target, = (r["requires"] for r in cases if r["function"] == rule)
            if rule == "root_struct_type":
                target[2][2][1][1][1][2] = 9
                module = "SizeCheckRoot"
            else:
                target[2][2] = 1 << 30
                module = "SizeCheckRead" if rule == "cc_memo_get2" else "SizeCheckWrite"
            changed = contracts.parse_contracts(json.dumps(cases).encode(), body.evidence).program()
            reject(changed, module)
        # Rebinding the nested preparation guard to an absent function
        # disables the check while leaving the source program untouched.
        reject(program.replace("K.CheckCall{4n,", "K.CheckCall{5n,"), "SizeCheckWrite")
    finally:
        (path / "Requires.bend").write_text(program)
    print("Rejected four altered helper contracts and a skipped nested call check")


def check(path, body):
    source = (ROOT / "examples/memo/size_class/conditions.json").read_bytes()
    spec = contracts.parse_contracts(source, body.evidence)
    (path / "Requires.bend").write_text(spec.program())
    shutil.copyfile(ROOT / "tests/layout_cases.bend", path / "LayoutCases.bend")
    for args in (["--verdict"], ["-o", "LayoutCases.bendtt"]):
        trial = subprocess.run(["bend", "LayoutCases.bend", *args], cwd=path, text=True,
                               capture_output=True, timeout=60)
        assert not trial.returncode, (trial.stdout + trial.stderr)[-700:]
        if "--verdict" in args:
            assert trial.stdout.strip() == kernel.VERDICT, trial.stdout[-700:]
    terms = (path / "LayoutCases.bendtt").read_text()
    spec.audit(terms, kernel.contract_nat, kernel.constructor)
    # Both link fields are observed i32s. Swapping them still produces a
    # well-typed contract, but it no longer describes the exported entry.
    for before, after in ((b'"next", "type_id"', b'"type_id", "next"'), (b'"flags", 19', b'"flags", 18')):
        assert source.count(before) == 1
        other = contracts.parse_contracts(source.replace(before, after), body.evidence)
        try:
            other.audit(terms, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "unexpected entry definition" in str(exc), exc
        else:
            raise AssertionError("altered layout contract accepted")
    # The diagnostic evaluator can exercise large unsigned magnitudes
    # without expanding a negative sentinel to a unary natural.
    book = ClosedBook(terms)
    yes = ("scalar", "shared", "nested", "padding", "negative")
    no = ("empty", "missing_declaration", "field_cycle", "child_cycle", "stale", "bad_next")
    for name in yes + no + ("width",):
        observed = book.quote(book.invoke(name.replace("_", "__"), ())).pretty()
        expected = "True{}" if name in yes else "False{}"
        if name != "width":
            expected = "S.Good{S.Bit{" + expected + "}}"
        assert observed == expected, (name, observed, expected)
    # These use the compiled projection and the actual packed fields.
    for name in ("consistent", "stale_child", "wrong_key", "cleared", "stale_root"):
        observed = book.quote(book.invoke(name.replace("_", "__"), ())).pretty()
        expected = "False{}" if name in ("stale_child", "stale_root") else "True{}"
        assert observed == expected, (name, observed, expected)
    print("BendTT checked seven ground equations. Exercised 12 entry and five cache cases and rejected two contract changes.")
    challenge_guards(path, source, body, spec.program())
