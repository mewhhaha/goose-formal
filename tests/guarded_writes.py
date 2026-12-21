"""Check guarded scan mutations against a cc_self_relative_image -O2 receipt.

Run python3 tests/guarded_writes.py PATH with the receipt or its directory.
"""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import reject_wasm
from trusted.kernel import VERDICT, digest


def scan(folder, record):
    # Change the bit tested for padding. Then change a break to a return
    # of false after restoring aliases. A constant/drop keeps the original
    # byte length and is valid in both Wasm and the checked decoder.
    reject_wasm(folder, record, [
        ("changed skip", "42808020", "42808010"),
        ("return instead of break", "410041ff017121072008240b0c04", "2008240b41001a410041ff01710f"),
    ], goal="GuardPath.actual", isolated=True)


def mutations(folder, record, *, fast=False):
    # Write to the neighboring pair on true. On false, two AND -1
    # instructions preserve the entire old word and lose the update.
    reject_wasm(folder, record, [
        ("wrong pair written", "414f71412072", "417371410872"),
        ("lost false update", "414f71411072", "417f71417f71"),
    ], goal="GuardStore.execute", isolated=True)
    if fast:
        return
    scan(folder, record)
    # Load the neighboring image-type pair instead of the self-image pair.
    reject_wasm(folder, record, [
        ("wrong pair read", "410476410371", "410276410371"),
    ], goal="GuardProbe.execute", isolated=True)
    # Select the setter using the last ok flag instead of the conjunction.
    reject_wasm(folder, record, [
        ("stale setter flag", "2003450d00", "2007450d00"),
    ], goal="GuardCommit.simulate", isolated=True)


def check(path, *, fast=False):
    folder = path if path.is_dir() else path.parent
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["verdict"] == VERDICT and record["function"] == "cc_self_relative_image"
    assert record["wasm"]["optimization"] == 2
    for name in ("Module.wasm", "capture.json", "Target.bend", "Proof.bendtt"):
        assert digest((folder / name).read_bytes()) == record["artifacts_sha256"][name], name
    mutations(folder, record, fast=fast)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--fast", action="store_true", help="check just the two altered stores")
    args = parser.parse_args()
    check(args.path, fast=args.fast)
