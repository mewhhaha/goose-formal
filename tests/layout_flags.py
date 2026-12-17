"""Check the mixed-width mask, row address and tag guard independently."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm


def scalar(folder, record):
    target = record["wasm"]
    assert target["empty_pages"] and not target["calls"] and "empty_channels" not in target
    reject_wasm(folder, record, [
        ("wrong high bit", "428080808008", "428080808004"),
        ("wrong mark", "23082103", "23052103"),
        ("inverted cleanup", "2003470440", "2003460440"),
    ], goal="execution")
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "scalar"))
        receipt = case / "receipt.json"
        image = case / "Module.wasm"
        data = image.read_bytes()

        def replay(error):
            receipt.write_text(json.dumps(record))
            result = subprocess.run([ROOT / "gooxedo", "replay", receipt, "--kernel-only"],
                                    text=True, capture_output=True)
            assert result.returncode and error in result.stderr, result.stderr[-350:]

        del target["empty_pages"]
        replay("Target.inputs")
        target["empty_pages"] = True
        tail = bytes.fromhex("7f 01 41 00 0b 7f 01 41 7f 0b 7f 01 41 00 0b")
        assert data.count(tail) == 1
        for global_id, offset in ((6, 3), (8, 13)):
            altered = data.replace(tail, tail[:offset] + b"\x01" + tail[offset + 1:])
            image.write_bytes(altered)
            record["artifacts_sha256"]["Module.wasm"] = hashlib.sha256(altered).hexdigest()
            replay(f"page resolver global {global_id}")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    reader = name.endswith("_valid")
    region = "region" in name
    assert {"translation", "preservation", "total",
            "execution", "compiled", "certified"} <= record["checks"].keys()
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    if name == "high_valid":
        return scalar(folder, record)
    assert "satisfiable" in record["checks"]

    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    shift, = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 43]
    op, = [n for n in nodes.values() if n["right"] == shift["id"]]
    one, count = nodes[shift["left"]], nodes[shift["right"]]
    field = nodes[op["left"]]
    reject_ir(ir, root, [
        (shift, "aux", 8), (shift, "integer", 44), (shift, "coerced_type", 8),
        (one, "integer", 2), (one, "type_id", 8), (count, "integer", -1),
        (count, "integer", 32), (count, "type_id", 8), (count, "captures", root),
        (op, "integer", 50 if reader else 36), (field, "type_id", 4),
        (nodes[field["left"]], "third", one["id"]),
        (nodes[field["left"]], "first", count["id"]),
        (nodes[field["left"]], "aux", 5),
    ])
    power = "428080c000" if region else "4280808001"
    access = "71" if reader else "72"
    changes = [
        ("other cache", power, "4280808001" if region else "428080c000"),
        ("wrong operator", power + "a7" + access, power + "a7" + ("72" if reader else "71")),
        ("wrong column", "41046a", "41086a"),
    ]
    if reader:
        changes.append(("inverted tag", "a746047f", "a747047f"))
    else:
        changes.append(("wrong row", "4104746a", "4103746a"))
    reject_wasm(folder, record, changes)


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/layout_flags"
    result = subprocess.check_output(
        [cli, "batch", source / "flags.goose", source / "plan.json", "--wasm", "-O2",
         "--check-calls"], text=True)
    module = Path(result.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")


if __name__ == "__main__":
    verify()
