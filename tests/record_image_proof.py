"""Check the record-image recursion on the compiler itself."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_wasm
from closed_terms import ClosedBook
from receiver_tables import constructor, program_files
from record_image import source_changes
from trusted import contracts, kernel


def conditions(folder):
    """The exported condition must follow the same chain as the recursion."""
    _, _, capture = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    entry, = (r for r in rules if r["function"] == "cg_record_image")
    along = entry["requires"]
    assert along[0] == "along" and len(along) == 6
    changed = [
        (2, ["field", "p", "nodes"], "another table for the bound"),
        (3, along[3][2], "a chain that starts below the first record type"),
        (4, along[4][1], "a tail field without a bound"),
        (4, along[4][2], "a query without its condition"),
        (5, along[5][2], "a step that never leaves the types"),
    ]
    for k, wrong, label in changed:
        old, along[k] = along[k], wrong
        req = contracts.parse_contracts(json.dumps(rules).encode(), capture.evidence)
        try:
            req.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc), (label, str(exc))
        else:
            raise AssertionError(f"accepted {label}")
        along[k] = old
    print("Rejected", len(changed), "changes to the chain condition")


def entries(folder):
    """Evaluate the entry condition on the tables of the recursion test."""
    # The condition refuses a tail outside the node table even if a
    # cached answer would stop the program before it reads that tail.
    expected = {**dict.fromkeys(["nested", "plain", "unbounded", "bounded", "variable", "fixed", "negative",
                                 "frozen", "scalar", "outside"], True),
                **dict.fromkeys(["cached", "child", "bytes", "missing", "deeper"], False), "cycle": None}
    tests = Path(__file__).parent
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        program_files(folder, case)
        for name in ("ReceiverTables.bend", "RecordImageTrials.bend", "RecordImageRequires.bend"):
            shutil.copyfile(tests / name, case / name)
        subprocess.run(["bend", "RecordImageRequires.bend", "-o", "Entry.bendtt"], cwd=case, check=True)
        text = (case / "Entry.bendtt").read_text()
    for name, answer in expected.items():
        book = ClosedBook(text)
        book.fuel = 10_000_000
        result = book.quote(book.invoke(name, ()))
        if answer is None:
            assert constructor(result) == "Fault", name
        else:
            bit, = result.args
            assert constructor(bit.args[0]) == str(answer), name
    print("Evaluated the chain condition on", len(expected), "pairs of tables")


def mutations(folder, record):
    groups = {
        "visit": [("ask about a type before the first record", "2001420d53047f", "2001420c53047f")],
        "answer": [("go on without a tail", "4200530b450d0041002102", "4201530b450d0041002102")],
        "reading": [("misread a cached answer", "0d00200742015121", "0d00200742005121")],
        "sorting": [("take another kind for an array", "420551450d", "420651450d"),
                    ("own an array of length zero", "4200530541000b0b10", "4201530541000b0b10")],
        "imaging": [("store another memo", "20002001420220002003ac10a913", "20002001420120002003ac10a913")],
        "known": [("lose the answer of the enum", "10a913047f41010520", "10a913047f41000520")],
    }
    with ThreadPoolExecutor(3) as pool:
        for trial in [pool.submit(reject_wasm, folder, record, [case], goal)
                      for goal, cases in groups.items() for case in cases]:
            trial.result()


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    source_changes(folder)
    conditions(folder)
    entries(folder)
    mutations(folder, record)
