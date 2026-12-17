"""Independently prove generated scalar leaves that have no compiled template."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from . import kernel, reference, syntax, wasm
from .capture import capture_root
from .kernel import constructor, digest, nat
from .modulecheck import same


HERE = Path(__file__).resolve().parent


def audit_minimum(book):
    # Rebuild the input bindings and both statements independently of
    # the proof text. In particular slot 2 is universally quantified.
    env = constructor("Goose_3a_EmptyEnv")
    slots = constructor("Wasm_3a_BaseLocals")
    for i in (0, 1):
        env = constructor("Goose_3a_Bind", nat(i), f"(Semantics_3a_word x{i})", env)
        slots = constructor("Wasm_3a_SetAt", nat(i), constructor("Wasm_3a_Long", f"x{i}"), slots)
    slots = constructor("Wasm_3a_SetAt", nat(2), constructor("Wasm_3a_Full32", "x2"), slots)
    kernel.input_definition(book, "Capture", [("x0", "Nat"), ("x1", "Nat")], "Goose_3a_Env", env)
    args = "∀+x0 : Nat -> ∀+x1 : Nat -> "
    result = "(Semantics_3a_word (Bool.pick -Nat (Cmp.is__lt (Signed_3a_compare +x1 +x0)) x1 x0))"
    goal = " == " + result + " : Semantics_3a_Value} ="
    source = "(Goose_3a_eval Capture_3a_tree +(Capture_3a_inputs x0 x1) +(.Semantics_3a_Exact, ()))"
    target = f"(Wasm_3a_run Target_3a_code {slots} x3)"
    expected = {"source : " + args + "{" + source + goal,
                "emitted : " + args + "∀x2 : Nat -> ∀x3 : Nat -> {" + target + goal}
    if not expected.issubset(book.splitlines()):
        raise ValueError("wrong signed minimum statements")


def prove(folder, archive, capture, body):
    """Elaborate with the pinned kernel in a clean directory, never in the archive."""
    for group in ("source", "wasm"):
        for stem in reference.LIBRARIES[group]:
            name = stem + ".bend"
            shutil.copyfile(HERE.parent / "src" / name, folder / name)
    captured = capture.modules()["Capture.bend"]
    (folder / "Capture.bend").write_text(captured)
    (folder / "Target.bend").write_text(
        "import Base\nimport ./Wasm.bend as W\nimport ./Encode.bend as E\n\n"
        + body.declaration(None) + "\n")
    shutil.copyfile(HERE / "min_i64.bend", folder / "Verify.bend")
    bend = shutil.which("bend")
    if not bend:
        raise ValueError("missing Bend compiler for scalar specialization")
    same(digest(Path(bend).read_bytes()), archive["bend"]["sha256"], "scalar proof elaborator")
    prover = kernel.kernel_path()
    same(digest(prover.read_bytes()), archive["bendtt"]["sha256"], "scalar proof kernel")
    proof = folder / "Proof.bendtt"
    env = dict(os.environ, BENDTT=str(HERE / "record.py"), GOOXEDO_KERNEL=str(prover), GOOXEDO_PROOF=str(proof))
    checked = subprocess.run([bend, "Verify.bend", "--verdict"], cwd=folder, env=env, capture_output=True)
    if checked.returncode or checked.stdout.decode().strip() != kernel.VERDICT or not proof.is_file():
        raise ValueError("scalar specialization proof failed: " +
                         (checked.stderr + checked.stdout).decode(errors="replace")[-460:])
    book = proof.read_text()
    reference.audit(folder, book, True, False)
    kernel.audit_tree(book, captured, capture.evidence["functions"])
    audit_minimum(book)


def check(ir, binary, indices, archive, folder, root, *, build=False):
    """One direct proof per concrete root, separate from the top-level tally."""
    variant = capture_root(ir, root, specialization=True)
    functions = variant.evidence["functions"]
    entry = functions[0]
    if (len(functions) != 1 or entry["function"] != "min" or entry.get("type_args") != [["T", 5]]
            or variant.parameters != [5, 5] or variant.results != [5] or variant.globals
            or variant.records or variant.memory or variant.evidence.get("intrinsics")):
        raise ValueError("unsupported scalar specialization")
    files = syntax.collect(variant.checked_rows, ir["sources"])
    for i, contents in files.items():
        same(digest(contents), archive["sources_sha256"][ir["sources"][i]], "scalar specialization source")
    reader, actual, meta = binary.body(indices[root])
    same(actual, (b"\x7e\x7e\x7f", b"\x7e"), "scalar specialization ABI")
    same(meta["exports"], [], "private specialization")
    same(meta["local_groups"], [[1, "i64"], [1, "i32"]], "scalar specialization locals")
    syntax.check_syntax(variant.evidence, variant.checked_rows, files, meta)

    def no_call(_):
        raise ValueError("expected a scalar Wasm leaf")

    start = reader.i
    body = wasm.Body.read(reader, no_call, [])
    saved = folder / f"specialization-{root}"
    with tempfile.TemporaryDirectory() as work:
        staging = Path(work).resolve()
        prove(staging, archive, variant, body)
        proof = (staging / "Proof.bendtt").read_bytes()
        encoded = kernel.audit_encoding(proof.decode(), reader.data, {
            "instruction_offset": start, "end_offset": len(reader.data)})
        if build:
            shutil.copytree(staging, saved)
        else:
            for name in staging.iterdir():
                if name.suffix in (".bend", ".bendtt"):
                    path = saved / name.name
                    if not path.is_file() or path.read_bytes() != name.read_bytes():
                        raise ValueError(f"missing or changed scalar specialization {name.name}")
    return {"root": root, "origin": ir["nodes"][root]["origin"], "function": entry["function"],
            "function_index": indices[root], "type_args": entry["type_args"],
            "instructions_sha256": encoded, "proof_sha256": digest(proof)}
