"""Cross-check old values, live borrows and updated receivers on the same table."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm

CHANGES = {
    "cached_width": [
        ("miss on positive", "4200530d00", "4200550d00"),
        ("wrong image width", "42182105", "42102105"),
        ("lose run update", "42202105", "42202106"),
        ("stale cache", "2006370300", "2001370300"),
    ],
    "repeated": [
        ("skip the initial miss", "20094200530d", "20094200550d"),
        ("test the wrong padding flag", "200c450d00", "200d450d00"),
        ("store the index", "2008370300", "2001370300"),
        ("read the wrong column", "29030021080240", "29030821080240"),
        ("return the index", "200721050c", "200121050c"),
    ],
    "save_width": [
        ("store beside width", "370300", "370308"),
        ("narrow store", "2004370300", "2000360200"),
        ("write index", "2004370300", "2001370300"),
    ],
    "read_back": [
        ("lose store", "2004370300", "2004370308"),
        ("read neighbor", "2903002103", "2903082103"),
        ("stale answer", "20030b", "20010b"),
    ],
    "read_live": [
        ("misplaced borrow", "20071012290300", "20001012290300"),
        ("wrong stored word", "2004370300", "2001370300"),
        ("wrong field", "2903002103", "2903082103"),
    ],
    "read_copy": [
        ("short copy", "4110fc0a0000", "4108fc0a0000"),
        ("wrong copy origin", "2009200a4110fc", "200920004110fc"),
        ("read neighbor", "2903002103", "2903082103"),
        ("skip frame restore", "2007240020030b", "2007210920030b"),
    ],
}


def reject_changes(folder, record):
    name = record["function"]
    ir, root, capture = checked_rows(folder)
    assert capture.revision == 0
    nodes = ir["nodes"]
    store = next(n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 21)
    field = nodes[store["left"]]
    index = nodes[field["left"]]
    changes = [(field, "type_id", 4), (index, "third", index["right"]), (store, "integer", 32)]
    if name != "save_width":
        call = next(n for n in nodes.values() if n["kind"] == 20)
        param = nodes[call["first"]]
        changes.append((param, "symbol", nodes[param["next"]]["symbol"]))
    if name == "read_live":
        decl = next(n for n in nodes.values() if n["kind"] == 10)
        changes.append((nodes[decl["right"]], "integer", 23))
    reject_ir(ir, root, changes)
    reject_wasm(folder, record, CHANGES[name])
    if name == "read_copy":
        assert record["checks"]["frame_limits"] == record["wasm"]["frame_limits"] == 2
        assert any("8 MiB" in part and "global 10" not in part for part in record["assumptions"])
        reject_wasm(folder, record, [
            ("different stack limit", "41808080044b", "41808080034b"),
        ], goal="limits")
        forged_limit(folder, record)


def forged_limit(folder, record):
    # The receipt must not be able to substitute a limit from a
    # nonexistent global, even without rerunning the Goose compiler.
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "false-bound"))
        receipt = case / "receipt.json"
        saved = json.loads(json.dumps(record))
        saved["wasm"]["frame_limits"] = saved["checks"]["frame_limits"] = 1
        receipt.write_text(json.dumps(saved))
        result = subprocess.run([ROOT / "gooxedo", "replay", receipt, "--kernel-only"],
                                text=True, capture_output=True)
        assert result.returncode and "frame limits differ" in result.stderr, result.stderr[-350:]


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/layout_updates"
    result = subprocess.check_output(
        [cli, "batch", source / "layout.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(result.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        folder = module.parent / f"function-{row['root']}"
        record = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
        reject_changes(folder, record)


if __name__ == "__main__":
    verify()
