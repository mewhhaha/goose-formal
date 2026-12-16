"""Mutation and runtime checks for the selfhost growth report."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import resize
from trusted.layout import layout

path = Path(sys.argv[1])
loops = json.loads(path.read_bytes())["wasm"]["growth"]
binary = (path.parent / "Module.wasm").read_bytes()
proof = path.parent / "Proof.bendtt"
resize.audit_proof(loops, proof)
subprocess.run(["node", str(Path(__file__).with_suffix(".mjs")), path], check=True)


def change(name, old, new, reject):
    loop = next(x for x in loops if x["name"] == name)
    start, stop = loop["instruction_offset"], loop["end_offset"]
    body = binary[start:stop]
    assert len(old) == len(new) and body.count(old) == 1
    modified = binary[:start] + body.replace(old, new) + binary[stop:]
    validate(loop, modified, reject)


def validate(loop, modified, reject):
    # Each counterexample must still typecheck as a Wasm program.
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=modified, check=True)
    machine = resize.Machine(layout(modified), loop["function_index"])
    data = bytes.fromhex(loop["source"])
    try:
        changed = machine.project(len(data), loop["record"])
    except ValueError as e:
        if reject and reject in str(e):
            return
        raise
    assert not reject and changed != data
    # Even if the source-side byte comparison were bypassed, a proof
    # about the old payload cannot be associated with the changed one.
    try:
        resize.audit_proof([{**loop, "target": changed.hex()}], proof)
    except ValueError as e:
        if "wrong growth statement" in str(e):
            return
        raise
    raise AssertionError("changed initializer accepted")


# Signed to unsigned comparison, wrong branch depth, stale length, and
# a payload byte different from the one quoted in the theorem.
change("gp_grow_u8", b"\x53\x45\x0d\x01", b"\x54\x45\x0d\x01", "LtS64")
change("gp_grow_u8", b"\x53\x45\x0d\x01", b"\x53\x45\x0d\x00", "BrIf:1")
change("gp_grow_u8", b"\x41\x01\x6a\x21", b"\x41\x00\x6a\x21", "I32:1")
change("gp_grow_tokens", b"\x41\x01\x21\x06\x20\x05\x41\x04", b"\x41\x02\x21\x06\x20\x05\x41\x04", None)
# Keep the function type and change only the host binding.
abort = b"\x05goose\x05abort"
assert binary.count(abort) == 1
validate(loops[0], binary.replace(abort, b"\x05goose\x05other"), "wrong pool failure import")
print("Rejected four type-correct loop mutations and a redirected abort import.")

# These affect only the activation prologue. Change the rounding shift,
# then point the page failure at the well-typed stack failure helper.
change("gp_grow_tokens", b"\x20\x03\x41\x10\x76", b"\x20\x03\x41\x0f\x76", "I32:16")


def leb(i):
    return bytes([i]) if i < 128 else bytes([128 | (i & 127)]) + leb(i >> 7)


token = next(x for x in loops if x["name"] == "gp_grow_tokens")
resume = b"\x00\x0b\x0b\x20\x03\x24\x00"
change(token["name"], b"\x10" + leb(token["page_failure"]["helper"]) + resume,
       b"\x10" + leb(token["stack_failure"]["helper"]) + resume, "wrong pool failure helper")
try:
    resize.audit_proof([{**token, "frame": token["frame"] + 1}], proof)
except ValueError as exc:
    if "wrong page statement" not in str(exc):
        raise
else:
    raise AssertionError("substituted stack frame accepted")
print("Rejected a wrong page shift, redirected page failure and a substituted frame width.")


def reject_encoding(work, name, before, after, label="code"):
    # Bypass the Python pattern matcher. Quote the modified module bytes
    # directly, retaining the original source, helper IDs and region bounds.
    loop = next(x for x in loops if x["name"] == name)
    start, end = loop["instruction_offset"], loop["end_offset"]
    body = binary[start:end]
    old, new = bytes.fromhex(before), bytes.fromhex(after)
    assert len(old) == len(new) and body.count(old) == 1
    changed = binary[:start] + body.replace(old, new) + binary[end:]
    subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                   input=changed, check=True)
    (work / "Check.bend").write_text(resize.proofs([loop], changed))
    result = subprocess.run(["bend", "Check.bend", "--verdict"], cwd=work, text=True, capture_output=True)
    if not result.returncode or f"Location: {label}{loop['root']}" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected encoding verdict for {name}: {(result.stdout + result.stderr)[-400:]}")


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    for lib in path.parent.glob("*.bend"):
        shutil.copyfile(lib, work / lib.name)
    reject_encoding(work, "gp_grow_opt_i32", "410021032002", "410121032002")  # nonzero fill
    reject_encoding(work, "gp_grow_cc_names", "53450d01", "54450d01")       # unsigned guard
    reject_encoding(work, "gp_grow_nodes", "41c000fc0a", "41bf00fc0a")     # 63 of 64 bytes
    reject_encoding(work, "gp_grow_cg_scan_patches", "20062008360200", "20062007360200")  # stale cursor
    reject_encoding(work, "gp_grow_cg_body_results", "4180016a2203", "41ff006a2203")  # short frame
    reject_encoding(work, "gp_grow_tokens", "1a0c000b0b", "1a0c010b0b")     # early exit
    reject_encoding(work, "gp_grow_tokens", "4101210620054104", "4100210620054104", "init")  # line zero
    reject_encoding(work, "gp_grow_nodes", "200441086a2105", "200441096a2105", "init")  # field gap
    reject_encoding(work, "gp_grow_cg_body_results", "4120fc0a00002004412a", "411ffc0a00002004412a",
                    "init")  # short literal copy
print("Bend rejected six loop and three initializer mutations independently of the Python matcher.")
