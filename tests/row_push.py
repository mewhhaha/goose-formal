"""M1 checks for extracted models, table update laws and optimized Wasm."""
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
    source.write_text(original)
    print("Bend rejected returning the new length and overwriting earlier rows.", flush=True)


def extraction(work, compiler, raw, targets):
    subprocess.run(["make", "-s", "build/extract", f"GOOSEW={compiler}"], cwd=ROOT, check=True)
    extract = ROOT / "build/extract"
    selectors = [arg for name, root in targets.items() for arg in (name, str(root))]
    models = subprocess.check_output([extract, *selectors], input=raw).split(b"\0")
    for name, model in zip(targets, models, strict=True):
        module = "".join(word.title() for word in name.split("_"))
        (work / f"{module}.bend").write_bytes(model)

    fixture = subprocess.check_output([compiler, "--library", "-O2", Path(__file__).with_suffix(".goose"),
                                       "--check", "--dump-ir"])
    (work / "Insert.bend").write_bytes(subprocess.check_output([extract, "insert"], input=fixture))
    for name, reason in (("wrong_table", "push must update the table whose length was saved"),
                         ("new_length", "expected return of the saved append index")):
        failure = subprocess.run([extract, name], input=fixture, capture_output=True)
        if not failure.returncode or reason.encode() not in failure.stderr:
            raise AssertionError(f"unexpected extraction result for {name}: {failure}")
    shutil.copyfile(Path(__file__).with_suffix(".bend"), work / "Check.bend")
    subprocess.run(["bend", "Check.bend", "--verdict"], check=True, cwd=work)
    print("Checked the four extracted M1 models and rejected two incorrect append patterns.", flush=True)


def machine(work, compiler, tree):
    cmd = [compiler, "--library", "-O2", (tree / "main.goose").resolve()]
    binary, stats = work / "Module.wasm", work / "Stats.json"
    subprocess.run([*cmd, "--wasm-stats", stats, "-o", binary], check=True)
    raw = subprocess.check_output([*cmd, "--check", "--dump-ir"])
    module = layout(binary.read_bytes())
    info = json.loads(stats.read_bytes())
    indices = checked_indices(json.loads(raw), module, info)
    targets = {}
    roots = {}
    for name, file in (("new_node", "model.goose"), ("parse_node", "parser.goose"),
                       ("life_new_set", "checker_lifetimes.goose"), ("cg_local", "codegen.goose")):
        entry, = [e for e in info["function_names"] if e["name"] == name
                  and Path(e["source"]) == (tree / file).resolve()]
        roots[name] = entry["id"]
        if name not in ("new_node", "parse_node"):
            continue
        index = indices[entry["id"]]
        _, signature, body = module.body(index)
        assert signature == (b"\x7f\x7e\x7e", b"\x7e")
        targets[name] = dict(index=index, start=body["instruction_offset"], end=body["end_offset"])
    extraction(work, compiler, raw, roots)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), binary, json.dumps(targets)], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        laws(Path(work))
        machine(Path(work), sys.argv[1], Path(sys.argv[2]))
