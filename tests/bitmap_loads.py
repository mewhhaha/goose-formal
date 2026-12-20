"""Re-encode incorrect u64 load indices and recheck the original execution lemmas."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import reject_wasm


def address(base, index):
    # local.get base, i32.wrap_i64, local.get index, i32.wrap_i64,
    # i32.const 3, i32.shl, i32.add. Leave the resolver and load intact.
    return f"20 {base:02x} a7 20 {index:02x} a7 41 03 74 6a"


def check_member(folder, name):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == name and record["wasm"]["optimization"] == 2
    # Keep each signed length test and any explicit unsigned guard unchanged.
    # The replacement locals are also i64. The standard engine must still
    # validate each modified module before BendTT rejects its execution.
    reject_wasm(folder, record, [
        ("cell instead of first word", address(6, 4), address(6, 3)),
        ("word instead of first group", address(6, 7), address(6, 4)),
    ], goal="BitmapPrefix.enter", isolated=True)
    reject_wasm(folder, record, [
        ("group instead of found word", address(6, 5), address(6, 3)),
    ], goal="BitmapWasm.picked", isolated=True)
    reject_wasm(folder, record, [
        ("old summary bits instead of next group", address(5, 3), address(5, 4)),
    ], goal="BitmapWasm.later", isolated=True)
