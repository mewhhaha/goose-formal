"""M1 checks for the logical table update and the two real Wasm node helpers."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted.layout import checked_indices, layout


def laws(work):
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    source = work / "RowPush.bend"
    cmd = ["bend", source.name, "--verdict"]
    subprocess.run(cmd, check=True, cwd=work)
    original = source.read_text()
    for before, after, theorem in (
        ("updated = S.apply(~push,table,item)\n  S.apply(~S.pair,saved,updated",
         "+updated = S.apply(~push,table,item)\n  S.apply(~S.pair,S.length(updated),updated", "saved_index"),
        ("head <> extend(tail,row)", "Nil{} <> extend(tail,row)", "prefix"),
    ):
        assert original.count(before) == 1
        source.write_text(original.replace(before, after))
        result = subprocess.run(cmd, cwd=work, text=True, capture_output=True)
        if not result.returncode or f"Location: {theorem}" not in result.stdout + result.stderr:
            raise AssertionError(result)
    print("Bend rejected returning the new length and overwriting earlier rows.", flush=True)


def machine(work, compiler, tree):
    cmd = [compiler, "--library", "-O2", (tree / "main.goose").resolve()]
    binary, stats = work / "Module.wasm", work / "Stats.json"
    subprocess.run([*cmd, "--wasm-stats", stats, "-o", binary], check=True)
    ir = json.loads(subprocess.check_output([*cmd, "--check", "--dump-ir"]))
    module = layout(binary.read_bytes())
    info = json.loads(stats.read_bytes())
    indices = checked_indices(ir, module, info)
    targets = {}
    for name, file in (("new_node", "model.goose"), ("parse_node", "parser.goose")):
        entry, = [e for e in info["function_names"] if e["name"] == name
                  and Path(e["source"]) == (tree / file).resolve()]
        index = indices[entry["id"]]
        _, signature, body = module.body(index)
        assert signature == (b"\x7f\x7e\x7e", b"\x7e")
        targets[name] = dict(index=index, start=body["instruction_offset"], end=body["end_offset"])
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), binary, json.dumps(targets)], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        laws(Path(work))
        machine(Path(work), sys.argv[1], Path(sys.argv[2]))
