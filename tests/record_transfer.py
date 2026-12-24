"""Check the destination selected by nested reborrows, including its ABI address."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
CHANGES = {
    "transfer": [("store wrong field", "370300", "370309"),
                 ("read old destination", "2000290301", "2001290301")],
    "reverse": [("copy to source", "20002103", "20012103"),
                ("load source from wrong offset", "2002290301", "2002290300")],
    "copy_current": [("alias the arguments", "20012102", "20002102"),
                     ("store wrong field", "370309", "370300")],
    "forward": [("forget the first call", "2001290309", "2001290300"),
                ("overwrite the result", "210520022005370300", "210520022005370309")],
}


def check(directory):
    receipt = json.loads((directory / "receipt.json").read_bytes())
    signature = receipt["signature"]
    name = receipt["function"]
    assert signature["receiver"] == int(name != "reverse")
    assert {"linear_store", "linear_load", "current_load"} <= set(receipt["checks"])
    subprocess.run(["node", ROOT / "tests/wasm.mjs", directory], check=True)
    reject_wasm(directory, receipt, CHANGES[name], "execution")

    def reject(folder, candidate, why):
        try:
            kernel.audit(folder, receipt["wasm"], candidate, name, receipt.get("contracts"))
        except ValueError as exc:
            assert why in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed record assignment in {name}")

    other = {**signature, "receiver": 1 - signature["receiver"]}
    reject(directory, other, "signature")
    reject(directory, {**signature, "receiver": bool(signature["receiver"])}, "signature")
    with tempfile.TemporaryDirectory() as work:
        changed = Path(shutil.copytree(directory, Path(work) / "changed"))
        path = changed / "capture.json"
        evidence = json.loads(path.read_bytes())
        evidence["functions"][0]["receiver"] = other["receiver"]
        path.write_text(json.dumps(evidence))
        reject(changed, other, "Target.inputs")
    print(name, "rejected three changed record assignments")


def pool_path(directory):
    receipt = json.loads((directory / "receipt.json").read_bytes())
    ir, root, body = checked_rows(directory)
    nodes = ir["nodes"]
    assert body.receiver == 1
    assert [f["name"] for f in body.fields] == ["symbols", "path_sym", "path_field", "path_imm"]
    assert [f["name"] for f in body.tables[0]["columns"]] == ["component_owner", "component"]
    stores = [n for n in nodes.values() if n["kind"] == 36]
    assert len(stores) == 3
    changes = []
    for store in stores:
        target = nodes[store["left"]]
        changes.extend([(target, "symbol", -1), (nodes[target["left"]], "integer", 0)])
    for read in (n for n in nodes.values() if n["kind"] == 22):
        changes.extend([(read, "type_id", 5), (nodes[read["right"]], "type_id", 4)])
    reject_ir(ir, root, changes)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", directory], check=True)
    reject_wasm(directory, receipt, [
        ("swap source columns", "41e0006a", "41e8006a"),
        ("wrong saved symbol", "200221030c01", "200521030c01"),
        ("choose other component", "4200590d00427f", "4200530d00427f"),
        ("lose sentinel", "427f2104", "42002104"),
        ("overwrite the first slot", "41ed016a", "41e5016a"),
        ("leave immediate flag set", "41002107", "41012107"),
        ("attempt write into program", "200141900210fd1741e501", "200041900210fd1741e501"),
    ])


def guarded():
    source = ROOT / "examples/guarded_edits"
    cli = ROOT / "gooxedo"
    output = subprocess.check_output(
        [cli, "batch", source / "edits.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    row, = json.loads(module.read_bytes())["functions"]
    folder = module.parent / f"function-{row['root']}"
    receipt = json.loads((folder / "receipt.json").read_bytes())
    ir, root, body = checked_rows(folder)
    assert body.receiver == 1
    nodes = ir["nodes"]
    ret, = [n for n in nodes.values() if n["kind"] == 33]
    guard, = [n for n in nodes.values() if n["kind"] == 27]
    changes = [(ret, "symbol", -1), (ret, "first", guard["left"]), (ret, "kind", 10),
               (ret, "coerced_type", 5), (guard, "third", guard["right"])]
    changes.extend((n, "type_id", 4) for n in nodes.values() if n["kind"] == 10)
    reject_ir(ir, root, changes)
    # The type of a block that always returns has no meaning. The rule for
    # one statement at a time does not ask for it, and its tree is another.
    tell_apart(ir, root, body, [(nodes[guard["right"]], "type_id", 0)])
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reject_wasm(folder, receipt, [
        ("read the new current value", "20012903092106", "20012903002106"),
        ("continue after the return", "3703000c01", "3703000c00"),
        ("ignore the guard", "2004450d00", "4100450d00"),
        ("lose the prior value", "20042006370309", "20042007370309"),
    ])


def verify(work, compiler):
    guarded()
    source = ROOT / "examples/record_transfer"
    cli = ROOT / "gooxedo"
    output = subprocess.check_output(
        [cli, "batch", source / "transfer.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")

    # Both cases type-check. Neither can be given a single independent output.
    bad = work / "unsupported.goose"
    bad.write_text("""struct State { saved: i64, untouched: u8, current: i64 }
fn move(src: State&, dst: State&) { dst.current = src.current; }
fn pair(a: State&, b: State&) { move(a,b); move(b,a); }
fn alias(a: State&, b: State&) { move(a,a); }
""")
    raw = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad])
    ir = json.loads(raw)
    for name, why in [("pair", "expected one writable record"), ("alias", "aliases another argument")]:
        root, = [n for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name]
        try:
            capture.capture_root(ir, root["id"])
        except ValueError as exc:
            assert why in str(exc), exc
        else:
            raise AssertionError(f"accepted {name}")
