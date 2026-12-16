"""Mutation and runtime checks for the selfhost growth report."""
import json
from pathlib import Path
import subprocess
import sys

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
