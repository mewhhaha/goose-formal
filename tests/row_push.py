"""M1 checks for extracted models, table update laws and optimized Wasm."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, syntax
from trusted.layout import checked_indices, layout


def laws(work):
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    source = work / "RowPush.bend"
    cmd = ["bend", source.name, "--verdict"]
    subprocess.run(cmd, check=True, cwd=work)
    for path, before, after, theorem in (
        (source, "updated = S.apply(~S.push_row,table,item)\n  S.apply(~S.pair,saved,updated",
         "+updated = S.apply(~S.push_row,table,item)\n  S.apply(~S.pair,S.length(updated),updated", "saved_index"),
        (work / "Semantics.bend", "head <> extend_rows(tail,row)", "Nil{} <> extend_rows(tail,row)", "prefix"),
        (work / "Semantics.bend", "head <> extend_cells(tail,cells)",
         "Nil{} <> extend_cells(tail,cells)", "materialized"),
    ):
        original = path.read_text()
        assert original.count(before) == 1
        path.write_text(original.replace(before, after))
        result = subprocess.run(cmd, cwd=work, text=True, capture_output=True)
        if not result.returncode or f"Location: {theorem}" not in result.stdout + result.stderr:
            raise AssertionError(result)
        path.write_text(original)
    print("Bend rejected returning the new length and overwriting earlier rows.", flush=True)


def translation(work, ir, root, model):
    # Rebuild the interpreter input from only its archived rows, check
    # the corresponding Goose source, then prove both translation and
    # preservation. No automatic totality or Wasm proof is assumed.
    captured = capture.capture_root(ir, root)
    syntax.check_syntax(captured.evidence, captured.checked_rows, syntax.collect(captured.checked_rows, ir["sources"]))
    (work / "Model.bend").write_bytes(model)
    (work / "CheckedRows.json").write_text(captured.rows_json())
    for name, content in captured.modules().items():
        (work / name).write_text(content)
    capture.replay_rows(work)
    (work / "PROOF.bend").write_text("import Base\n")
    subprocess.run(["bend", "Verify.bend", "--verdict"], check=True, cwd=work)


def rejected(ir, name, reason):
    try:
        capture.capture(ir, name)
    except ValueError as exc:
        if reason in str(exc):
            return
        raise
    raise AssertionError(f"capture accepted {name} despite {reason}")


def changed_constructor(ir):
    # Exercise the independent checker without invoking the
    # extractor. The layout and the caller's source remain unchanged.
    accepted = capture.capture(ir, "insert")
    item = accepted.evidence["functions"][0]["row_constructor"]["item"]
    nodes = ir["nodes"]
    tag, index, spare = capture.chain(nodes, nodes[item]["first"])
    tag["symbol"], index["symbol"] = index["symbol"], tag["symbol"]
    rejected(ir, "insert", "wrong push initializer field")
    tag["symbol"], index["symbol"] = index["symbol"], tag["symbol"]
    default = nodes[spare["right"]]
    default["integer"] = 1
    rejected(ir, "insert", "push default differs from declaration")
    default["integer"] = 0

    # A missing '=' leaves every captured name and literal at its old
    # byte position. The declaration parser must still reject the edit.
    sources = syntax.collect(accepted.checked_rows, ir["sources"])
    sources[0] = sources[0].replace(b"spare: i64 = 0", b"spare: i64   0")
    try:
        syntax.check_syntax(accepted.evidence, accepted.checked_rows, sources)
    except ValueError as exc:
        if "row default differs from source" not in str(exc):
            raise
    else:
        raise AssertionError("missing field default accepted")


def extraction(work, compiler, raw, ir, targets):
    subprocess.run(["make", "-s", "build/extract", f"GOOSEW={compiler}"], cwd=ROOT, check=True)
    extract = ROOT / "build/extract"
    selectors = [arg for name, root in targets.items() for arg in (name, str(root))]
    models = subprocess.check_output([extract, *selectors], input=raw).split(b"\0")
    for name, model in zip(targets, models, strict=True):
        module = "".join(word.title() for word in name.split("_"))
        (work / f"{module}.bend").write_bytes(model)
        print(f"Checking {name} against independent capture", flush=True)
        translation(work, ir, targets[name], model)

    fixture = subprocess.check_output([compiler, "--library", "-O2", Path(__file__).with_suffix(".goose"),
                                       "--check", "--dump-ir"])
    example = json.loads(fixture)
    model = subprocess.check_output([extract, "insert"], input=fixture)
    (work / "Insert.bend").write_bytes(model)
    root = capture.select(example, "insert")["id"]
    translation(work, example, root, model)
    rejected(example, "wrong_table", "push must update the mutable table")
    rejected(example, "new_length", "expected return of the saved append index")
    changed_constructor(example)
    for name, reason in (("wrong_table", "push must update the table whose length was saved"),
                         ("new_length", "expected return of the saved append index")):
        failure = subprocess.run([extract, name], input=fixture, capture_output=True)
        if not failure.returncode or reason.encode() not in failure.stderr:
            raise AssertionError(f"unexpected extraction result for {name}: {failure}")
    shutil.copyfile(Path(__file__).with_suffix(".bend"), work / "Check.bend")
    subprocess.run(["bend", "Check.bend", "--verdict"], check=True, cwd=work)
    print("Checked all four M1 models and rejected incorrect receivers, returns, fields and defaults.", flush=True)


def machine(work, compiler, tree):
    cmd = [compiler, "--library", "-O2", (tree / "main.goose").resolve()]
    binary, stats = work / "Module.wasm", work / "Stats.json"
    subprocess.run([*cmd, "--wasm-stats", stats, "-o", binary], check=True)
    raw = subprocess.check_output([*cmd, "--check", "--dump-ir"])
    module = layout(binary.read_bytes())
    info = json.loads(stats.read_bytes())
    ir = json.loads(raw)
    indices = checked_indices(ir, module, info)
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
    extraction(work, compiler, raw, ir, roots)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), binary, json.dumps(targets)], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        laws(Path(work))
        machine(Path(work), sys.argv[1], Path(sys.argv[2]))
