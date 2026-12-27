"""Reject changed instructions in the compiled decimal writers.

Every case is still a valid module. The proof must fail at the named lemma.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import runpy
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from changes import reject_wasm
from trusted import kernel

CASES = ("cc_u64", "cc_number")

# Label, original bytes and changed bytes, by the lemma that must fail.
CHANGES = {
    "cc_u64": {
        "DecimalUnsigned.emitted": [
            ("one digit guard", "420a5a", "420b5a"),
            ("one digit exit", "1a0c010b", "1a0c000b"),
            ("zero fill length", "41004114fc0b", "41004113fc0b"),
            ("zero fill value", "41004114fc0b", "41014114fc0b"),
            ("array copy length", "4114fc0a", "4110fc0a"),
            ("element fill order", "2009410110fd17200a3a0000200841016a2108", "200841016a21082009410110fd17200a3a0000"),
            ("first position", "4214210b2001", "4213210b2001"),
        ],
        "DecimalCall.stop": [("loop test", "420058", "420158")],
        "DecimalCall.step": [
            ("decrement", "42017d", "42027d"),
            ("array bound", "200b42145a", "200b42155a"),
            ("digit base", "4230200c", "4231200c"),
            ("remainder", "420a82", "420982"),
            ("quotient", "420a80", "420b80"),
        ],
    },
    "cc_number": {
        "DecimalNumber.emitted": [
            ("sign guard", "4200530d", "4201530d"),
            ("one digit guard", "420a59", "420b59"),
            ("two digit guard", "42e40059", "42e50059"),
            ("tens digit", "2001420a80", "2001420b80"),
            ("units digit", "2001420a82", "2001420982"),
            ("magnitude", "4200200b7d", "4201200b7d"),
            ("end of the signed scratch", "41206a2204", "411f6a2204"),
        ],
        "DecimalCall.step": [
            ("remainder", "200c420a82", "200c420982"),
            ("quotient", "200c420a80", "200c420b80"),
        ],
        "DecimalMinus.step": [
            ("negative remainder", "200b420a82", "200b420982"),
            ("negative quotient", "200b420a80", "200b420b80"),
            ("negative digit base", "41306a3a", "41316a3a"),
        ],
        "DecimalMinus.signed0": [
            ("minus sign", "412d3a", "412b3a"),
            ("text length", "200420066b", "200620046b"),
        ],
    },
}

# Constants whose change also gives other output in Node.
OBSERVED = {
    "entry": (87, 10, 11),
    "exit": (300, 1, 0),
    "start": (441, 20, 19),
    "test": (455, 0, 1),
    "position": (462, 1, 2),
    "remainder": (503, 10, 9),
    "quotient": (528, 10, 11),
}


def check_scope(folder, record):
    """Keep the proof intact while changing only the space promised by the caller."""
    cli = runpy.run_path(str(HERE.parent / "gooxedo"))
    captured = cli["replay_rows"](folder)
    audit = cli["audit_growth_scope"]
    audit(record, captured)
    assumptions = record["assumptions"]
    space, = (s for s in assumptions if "before the control block" in s)
    for replacement in ("", "One byte of output space always suffices."):
        altered = [replacement if line == space else line for line in assumptions]
        try:
            audit({**record, "assumptions": [s for s in altered if s]}, captured)
        except ValueError as exc:
            assert "growth assumptions mismatch" in str(exc), exc
        else:
            raise AssertionError("accepted a changed output reservation")


def outputs(name, folder, target):
    path = folder / "Module.wasm"
    index, start = target["function_index"], target["instruction_offset"]
    if name == "cc_number":
        subprocess.run(["node", HERE / "signed_decimal.mjs", str(index), str(start)],
                       input=path.read_bytes(), check=True)
        return
    code = path.read_bytes()[start:target["end_offset"]]
    changes = {}
    for label, (offset, old, new) in OBSERVED.items():
        assert code[offset] == old, label
        changes[label] = (offset, new)
    subprocess.run(["node", HERE / "decimal_loop.mjs", path, str(index), str(start), json.dumps(changes)], check=True)


def reservation(folder, record):
    """Check that the receipt covers the actual text plus any spare space."""
    signed = record["function"] == "cc_number"
    kind = "signed" if signed else "unsigned"
    assumptions = [s for s in record["assumptions"] if "before the control block" in s]
    assert len(assumptions) == 1
    assert f"enough writable bytes for the {kind} decimal text of p1" in assumptions[0]
    assert "20 writable bytes" not in assumptions[0]
    book = (folder / "Proof.bendtt").read_text()
    statement = record["checks"]["capacity"]
    expected = "BACKEND_3a_capacity : " + statement + " ="
    assert book.count(expected) == 1

    def audit(text):
        return kernel.exact_checks(text, record["signature"], record["wasm"], None, None)

    assert audit(book)["capacity"] == statement
    word = "(Semantics_3a_bits64 x1)"
    spelling = (f"(Semantics_3a_signed__digits +{word})" if signed else
                f"(Semantics_3a_digits__of +{kernel.nat(20)} {word})")
    for before, after in (
            ("(Nat.add x4 ", "(Nat.add x1 "),
            (f"(Semantics_3a_count {spelling})", "(Semantics_3a_count x0)"),
            ("(.Wasm_3a_Output, (x2, ", "(.Wasm_3a_Output, (x3, "),
            (word, "(Semantics_3a_bits64 x4)")):
        assert before in expected
        changed = book.replace(expected, expected.replace(before, after))
        try:
            audit(changed)
        except ValueError as error:
            assert "BACKEND_3a_capacity" in str(error), error
        else:
            raise AssertionError(f"accepted a changed decimal reservation at {before}")
    print("Verified the exact output reservation and rejected four altered statements")


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    if "capacity" in record["checks"]:
        check_scope(folder, record)
    name = record["function"]
    assert name in CASES and record["wasm"]["spare_bytes"] == 20
    assert not record["wasm"].get("spare_lengths")
    reservation(folder, record)
    outputs(name, folder, record["wasm"])
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        list(pool.map(lambda item: reject_wasm(folder, record, item[1], goal=item[0]),
                      CHANGES[name].items()))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
