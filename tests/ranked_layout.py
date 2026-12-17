"""Exercise the actual ranked-layout precondition with projected compiler columns."""
from pathlib import Path
import shutil
import subprocess

from closed_terms import ClosedBook
from trusted import contracts, kernel

ROOT = Path(__file__).resolve().parents[1]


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
    print("BendTT checked the graph invariant and four examples. Exercised 12 entry cases and rejected two changes.")
