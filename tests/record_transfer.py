"""Check the destination selected by nested reborrows, including its ABI address."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import reject_wasm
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


def verify(work, compiler):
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
