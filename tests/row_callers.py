"""Recheck the original 29 M1 callers, including the ones still blocked."""
import csv
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from row_push import ROOT, capture, translation
from tools import extractor
from tools.manifest import diagnose
from trusted.contracts import read_contracts
from trusted.layout import checked_indices, layout
from trusted.obligations import require_total
from trusted.wasm import decode


HELPERS = {"new_node", "parse_node", "life_new_set", "cg_local"}
NODE_CALLERS = {
    "parse_coro_state_field", "check_expansion_fixed", "coro_ident", "coro_frame_field",
    "operation_type", "operation_ident", "operation_integer", "operation_bool",
    "operation_member", "operation_index", "operation_binary", "operation_leaf_binary",
}
LOCAL_CALLERS = {"cg_save", "cg_tee"}


def result_laws(work, ir, root, model):
    # Reuse the actual new_node law and its checked precondition. The
    # caller proofs import the same extracted models used for translation.
    directory = ROOT / "examples/row_push/node"
    callee = capture.capture_root(ir, root)
    contracts = read_contracts(directory / "new_node.json", callee.evidence)
    modules = callee.modules()
    modules["Requires.bend"] = contracts.program()
    require_total(modules, callee, None, (directory / "PROOF.bend").read_text(), contracts)
    (work / "Model.bend").write_bytes(model)
    for name, content in modules.items():
        (work / name).write_text(content)
    for name in ("LAWS.bend", "PROOF.bend"):
        shutil.copyfile(directory / name, work / name)
    shutil.copyfile(Path(__file__).with_suffix(".bend"), work / "Check.bend")
    subprocess.run(["bend", "Check.bend", "--verdict"], check=True, cwd=work)


def appended_rows(work, ir, root, indices, module, count, theorem):
    # A nested call can update the second row, or add a third row to
    # a chain. Check the optimized bodies with symbolic inputs.
    captured = capture.capture_root(ir, root)
    source = Path(ir["sources"][captured.evidence["functions"][0]["source"]])
    target = decode(ir, captured, source, indices, module)
    assert target.metadata["reserved_rows"] == count and target.metadata["reserved_row_bytes"] == 64 * count
    code, _ = target.modules(captured, manual=True)
    # Keep the byte, linkage and scratch proofs. The standalone theorem
    # below states the machine result directly, without source agreement.
    quotation, marker, _ = code.partition("law execution:")
    assert marker
    (work / "Target.bend").write_text(quotation)
    shutil.copyfile(Path(__file__).with_name(theorem), work / "Check.bend")
    subprocess.run(["bend", "Check.bend", "--verdict"], check=True, cwd=work)
    print(f"Checked the {count}-row Wasm result for {captured.evidence['function']}.")


def check(compiler, tree, work):
    data = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", tree / "main.goose"])
    ir = json.loads(data)
    sources = {i: Path(p).read_bytes() for i, p in enumerate(ir["sources"])}
    modules = [Path(p).name for p in ir["sources"]]
    with (ROOT / "docs/backlog.csv").open() as source:
        rows = list(csv.DictReader(source))
    helpers = {r["root_id"] for r in rows if r["function"] in HELPERS}
    callers = [r for r in rows if r["blocker_id"] in helpers and r["root_id"] not in helpers]
    assert len(helpers) == 4 and len(callers) == 29

    accepted = {}
    for r in callers:
        name = r["function"]
        root = capture.select(ir, name, module=modules.index(r["file"]))["id"]
        reason, blocker = diagnose(ir, root, sources)
        if reason:
            target = ir["tokens"][ir["nodes"][blocker]["token"]]["text"]
            print(f"{name} stopped at {target} ({reason})")
            assert target not in HELPERS, (name, reason)
        else:
            accepted[name] = root
    expected = NODE_CALLERS | LOCAL_CALLERS
    assert expected <= accepted.keys(), expected - accepted.keys()

    # Exercise the actual optimized entry points against independent oracles.
    wasm, stats = work / "Module.wasm", work / "Stats.json"
    subprocess.run([compiler, "--library", "-O2", tree / "main.goose", "--wasm-stats", stats,
                    "-o", wasm], check=True)
    module = layout(wasm.read_bytes())
    indices = checked_indices(ir, module, json.loads(stats.read_bytes()))
    functions = {name: indices[accepted[name]] for name in sorted(NODE_CALLERS)}
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), wasm, json.dumps(functions)], check=True)
    for name in sorted(LOCAL_CALLERS):
        captured = capture.capture_root(ir, accepted[name])
        source = Path(ir["sources"][captured.evidence["functions"][0]["source"]])
        target = decode(ir, captured, source, indices, module)
        probe = {"function": name, "wasm": {**target.metadata, "optimization": 2}}
        result = subprocess.check_output(["node", ROOT / "tests/events.mjs", work, "--probe"],
                                         input=json.dumps(probe).encode())
        assert json.loads(result) == {"name": name, "optimization": 2, "count": 42}
        print(f"{name} passed 42 local allocation and emission cases.")

    args = [arg for name, root in accepted.items() for arg in (name, str(root))]
    root = capture.select(ir, "new_node", module=modules.index("model.goose"))["id"]
    args.extend(("new_node", str(root)))
    models = subprocess.check_output([*extractor.command(len(data)), *args], input=data).split(b"\0")
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    new_node = models.pop()
    imports = {
        "operation_integer": "IntegerNode.bend", "operation_bool": "BooleanNode.bend",
        "operation_type": "TypeNode.bend", "operation_binary": "BinaryNode.bend",
        "coro_ident": "Coro.bend", "operation_member": "Member.bend",
    }
    for (name, caller), model in zip(accepted.items(), models, strict=True):
        print(f"Checking {name}", flush=True)
        translation(work, ir, caller, model)
        if name == "operation_index":
            appended_rows(work, ir, caller, indices, module, 3, "row_index.bend")
        if name == "check_expansion_fixed":
            appended_rows(work, ir, caller, indices, module, 2, "row_expansion.bend")
        if name in imports:
            (work / imports[name]).write_bytes(model)
    result_laws(work, ir, root, new_node)
    print(f"Checked the returned index and complete table for {len(imports)} caller models.")
    print(f"Checked translation and arithmetic preservation for {len(accepted)}/{len(callers)} callers.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(sys.argv[1], Path(sys.argv[2]).resolve(), Path(folder))
