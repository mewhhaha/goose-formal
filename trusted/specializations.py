"""Check a specialized byte-slice predicate against its proved origin."""
import json
from pathlib import Path

from . import modulecheck, syntax, wasm
from .capture import capture_root, row
from .kernel import digest


def checked_json(path, sha):
    raw = path.read_bytes()
    modulecheck.same(digest(raw), sha, path.name)
    return json.loads(raw)


def compare_body(binary, original, variant):
    left, signature, _ = binary.body(original)
    right, actual, _ = binary.body(variant)
    modulecheck.same(actual, signature, "specialization ABI")
    # Reader.data includes the local declarations before the first opcode.
    modulecheck.same(right.data, left.data, "specialization Wasm body")


def compare_variant(ir, binary, indices, archive, members, folder, root):
    node = row(ir["nodes"], root)
    origin = node["origin"]
    if origin not in members or members[origin]["requires"] is not None:
        raise ValueError(f"{root} needs a replayed, unconditional origin")
    original = row(ir["nodes"], origin)
    modulecheck.same(node["token"], original["token"], "specialization declaration")
    path = modulecheck.member(folder, origin)
    receipt = checked_json(path, members[origin]["receipt_sha256"])
    if receipt.get("contracts") or receipt.get("returns") or "compiled" not in receipt["checks"]:
        raise ValueError("expected an unconditional compiled predicate without summaries")
    modulecheck.same(receipt["wasm"]["function_index"], indices[origin], "origin binding")
    compare_body(binary, indices[origin], indices[root])

    variant = capture_root(ir, root, specialization=True)
    functions = variant.evidence["functions"]
    if (len(functions) != 1 or variant.results != [1] or "frozen_slice_id" not in functions[0]
            or not variant.parameters or set(variant.parameters) != {12}):
        raise ValueError("expected a leaf predicate over byte views")
    source = syntax.collect(variant.checked_rows, ir["sources"])
    for i, contents in source.items():
        modulecheck.same(digest(contents), archive["sources_sha256"][ir["sources"][i]], "source")
    target = wasm.decode(ir, variant, Path(ir["sources"][functions[0]["source"]]), indices, binary)
    syntax.check_syntax(variant.evidence, variant.checked_rows, source, target.metadata)

    # Requote in a fresh frame, so slots start at zero just as in the
    # origin proof. Compare the entire terms, including input bindings.
    hashes = receipt["artifacts_sha256"]
    tree = variant.modules()["Capture.bend"]
    machine, _ = target.modules(variant, manual="BACKEND.bend" in hashes)
    modulecheck.same(digest(tree.encode()), hashes["Capture.bend"], "specialization source tree")
    modulecheck.same(digest(machine.encode()), hashes["Target.bend"], "specialization target")
    return origin
