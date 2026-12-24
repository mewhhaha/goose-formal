"""Functions that return a second result through a reference to a number."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from branch_walks import check_examples
from changes import reject_wasm
from tools import extractor
from trusted import capture, kernel, layout
from trusted.contracts import read_contracts

SOURCE = Path(__file__).with_suffix(".goose")
# Label, original bytes and changed bytes.
CHANGES = {
    "cg_const_divisor": [
        ("width test", "42c000530d00", "42c000570d00"),
        ("mask", "42017d86", "42027d86"),
        ("limit test", "200a570d01", "200a590d01"),
        ("another value", "2005410810fd17200a3703", "2005410810fd1720093703"),
    ],
    "cc_const_scalar_elem": [
        ("negation", "7d210c", "7c210c"),
        ("largest number", "80808080f8ff005a", "80808080f0ff005a"),
        ("order", "8080f8ff005a", "8080f8ff0056"),
        ("sign", "7f85210e", "7f84210e"),
        ("another value", "200e210a2006", "200d210a2006"),
    ],
}


# Why the capture refuses each of these. The generated reader has to refuse them too.
REFUSED = {
    "both": "expected ordinary record",
    "beside": "expected ordinary record",
    "apart": "expected ordinary record",
    "converts": "expected a store of a number with the same type",
    "adds": "expected a store of a number with the same type",
    "widened": "wrong return types",
    "unread": "one statement at a time: expected ordinary record",
}


def row(*cells):
    return "[" + ",".join(f"{x}n" for x in cells) + "]"


def pair(answer, value):
    return f"S.apply(~S.pair,{answer},S.put(0n,{value},S.blank()))"


def models(goosew):
    """Evaluate the source and the model, and let both readers refuse the same functions."""
    rows = f"[{row(4, 7, 1)},{row(5, 6, 0)}]"
    goals = {
        "find_kind": [(f"{rows},9n,0n", pair("S.bit(True{})", "S.word(4n)")),
                      (f"{rows},9n,1n", pair("S.bit(False{})", "S.word(9n)")),
                      (f"{rows},9n,2n", pair("S.bit(False{})", "S.word(9n)"))],
        "magnitude": [("6n,9n,5n,1n", pair("S.bit(True{})", "S.word(5n)")),
                      # The branch changes both locals, and the other arm returns early.
                      ("6n,9n,1n,0n", pair("S.bit(True{})", "S.word(7n)")),
                      ("6n,9n,1n,1n", pair("S.bit(True{})", "S.word(7n)")),
                      ("0n,9n,1n,1n", pair("S.bit(False{})", "S.word(9n)"))],
        "raise": [("3n,5n", pair("S.word(5n)", "S.word(5n)")), ("5n,3n", pair("S.word(5n)", "S.word(5n)"))],
        "mark": [("True{},4n", pair("S.bit(True{})", "S.bit(False{})")),
                 ("False{},3n", pair("S.bit(False{})", "S.bit(True{})"))],
        "small": [(f"{rows},9n,1n", "S.put(0n,S.word(6n),S.blank())"),
                  (f"{rows},9n,2n", "S.put(0n,S.word(9n),S.blank())")],
    }
    for name, cases in goals.items():
        folder = Path(subprocess.check_output([HERE.parent / "gooxedo", "goals", SOURCE, name], text=True).splitlines()[-1])
        check_examples(folder, [(args, True, answer) for args, answer in cases], model=True, evaluate=True)
    print("Evaluated", sum(map(len, goals.values())), "calls with a number as output")
    dump = subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", SOURCE])
    ir = json.loads(dump)
    for name, why in REFUSED.items():
        root = capture.select(ir, name)["id"]
        try:
            capture.capture_root(ir, root)
        except ValueError as error:
            assert why in str(error), f"{name}: {error}"
        else:
            raise AssertionError(f"captured {name}")
        run = subprocess.run([*extractor.command(len(dump)), name, f"={root}"], input=dump, capture_output=True)
        assert run.returncode, f"the generated reader takes {name}"
    print("Refused", len(REFUSED), "functions outside the rule")


def audited(folder, record):
    """The kernel derives the width of the number and its place from the source."""
    source = json.loads((folder / "capture.json").read_bytes())
    proof, module = (folder / "Proof.bendtt").read_text(), (folder / "Module.wasm").read_bytes()
    contracts = read_contracts(folder / "contracts.json", source)

    def audit(change=lambda data, receipt: None):
        data, receipt = copy.deepcopy(source), copy.deepcopy(record)
        change(data, receipt)
        signature, target = receipt["signature"], receipt["wasm"]
        kernel.audit_inputs(proof, signature, data, record["function"], target)
        layout.audit_layout(module, target, data["functions"])
        kernel.exact_checks(proof, signature, target, contracts, None)

    def numbers(data, receipt):
        return data["functions"][0]["projected"]["others"][-1], receipt["signature"]["projected"]["others"][-1]

    def both(**keys):
        return lambda d, r: [n.update(copy.deepcopy(keys)) for n in numbers(d, r)]

    def field(**keys):
        return lambda d, r: [n["observed"][0].update(keys) for n in numbers(d, r)]

    def emission(**keys):
        return lambda d, r: [e.update(keys) for e in (d["functions"][0]["emission"], r["signature"]["emission"])]

    audit()
    trials = {
        "a wider number": both(bytes=16, sizes=[16]),
        "a narrower number": both(bytes=4, sizes=[4]),
        "a Boolean": both(element=1, fields=[1], name="bool&", bytes=1, sizes=[1]),
        "another type": field(type=4),
        "another place": field(offset=8),
        "another ordinal": field(ordinal=1),
        "another name": both(name="i64[>..]&"),
        "the program as output": emission(written=0),
        "a store to another field": emission(stores=[1]),
        "another shape": lambda d, r: [e.pop("steps") for e in (d["functions"][0]["emission"], r["signature"]["emission"])],
        "another position": lambda d, r: r["signature"].update(written=2),
    }
    for label, change in trials.items():
        try:
            audit(change)
        except ValueError:
            continue
        raise AssertionError(f"accepted {label}")
    print(f"Rejected {len(trials)} changes to the evidence")


def check(folder, everything=False):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", HERE / "wasm.mjs", folder], check=True)
    audited(folder, record)
    # Each change takes the kernel a minute, so a check only tries two.
    # `python3 tests/scalar_outputs.py --all FOLDER` tries them all.
    changes = CHANGES[record["function"]]
    reject_wasm(folder, record, changes if everything else changes[-2:], goal="BACKEND.ran", isolated=True)


if __name__ == "__main__":
    paths = [path for path in sys.argv[1:] if path != "--all"]
    models(os.environ.get("GOOSEW", "goosew"))
    for path in paths:
        check(path, "--all" in sys.argv)
