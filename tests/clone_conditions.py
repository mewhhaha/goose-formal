"""Replay the archived clone rank on concrete entry cases in BendTT."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from closed_terms import ClosedBook
from trusted import contracts, kernel


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_text())["functions"]
        member, = (f for f in members if f["function"] == "cc_needs_clone")
        folder /= f"function-{member['root']}"
    source = json.loads((folder / "capture.json").read_text())
    assert source["function"] == "cc_needs_clone"
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for file in folder.glob("*.bend"):
            shutil.copyfile(file, dest / file.name)
        shutil.copyfile(Path(__file__).with_name("clone_cases.bend"), dest / "CloneExamples.bend")
        for args in (["--verdict"], ["-o", "Examples.bendtt"]):
            trial = subprocess.run(["bend", "CloneExamples.bend", *args], cwd=dest, capture_output=True, text=True)
            assert trial.returncode == 0, (trial.stdout + trial.stderr)[-700:]
            if "--verdict" in args:
                assert trial.stdout.strip() == kernel.VERDICT, trial.stdout[-500:]
        terms = (dest / "Examples.bendtt").read_text()
        contracts.read_contracts(folder / "contracts.json", source).audit(terms, kernel.contract_nat, kernel.constructor)
        # The diagnostic evaluator can represent the final all-ones link
        # without expanding a unary i32. It grants no proof verdict.
        book = ClosedBook(terms)
        for name in ("ranked", "ranked__limit", "ranked__cutoff"):
            assert book.quote(book.invoke(name, ())).pretty() == "S.Good{S.Bit{True{}}}", name
        print("BendTT checked three table outcomes, a valid array and two rejected cycles")
        print("Exercised the nonempty tuple entry at depths 0, 64 and 65")


if __name__ == "__main__":
    check(sys.argv[1])
