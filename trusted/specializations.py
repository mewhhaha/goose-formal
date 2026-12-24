"""Validate generated callees by direct proof or by transfer from a proved origin."""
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


def check_variant(ir, binary, indices, archive, members, folder, root, *, build=False):
    origin = row(ir["nodes"], root)["origin"]
    if origin >= 0 and origin not in members and row(ir["nodes"], origin)["flags"] & 128:
        # A generic template need not have executable code. Bind the
        # proof to the generated instance instead of trusting the origin.
        from . import scalar
        return scalar.check(ir, binary, indices, archive, folder, root, build=build)
    original = compare_variant(ir, binary, indices, archive, members, folder, root)
    return {"root": root, "origin": original}


def byte_predicate(variant):
    return variant.results == [1] and variant.parameters and set(variant.parameters) == {12}


def byte_writer(variant):
    """A function that only appends to its first argument, an exclusive array of bytes."""
    entry = variant.evidence["functions"][0]
    writer = entry.get("writer")
    return (writer is not None and variant.results == [] and writer["name"] == "u8[>..]&" and "slice_id" not in writer
            and entry["params"][:1] == [writer["id"]] and variant.parameters[1:] == [12])


def compare_variant(ir, binary, indices, archive, members, folder, root):
    node = row(ir["nodes"], root)
    origin = node["origin"]
    if origin not in members or members[origin]["requires"] is not None:
        raise ValueError(f"{root} needs a replayed, unconditional origin")
    original = row(ir["nodes"], origin)
    modulecheck.same(node["token"], original["token"], "specialization declaration")
    path = modulecheck.member(folder, origin)
    receipt = checked_json(path, members[origin]["receipt_sha256"])
    if receipt.get("contracts") or receipt.get("returns") or "partial" in receipt or "compiled" not in receipt["checks"]:
        raise ValueError("expected an unconditional compiled predicate without summaries")
    modulecheck.same(receipt["wasm"]["function_index"], indices[origin], "origin binding")
    compare_body(binary, indices[origin], indices[root])

    variant = capture_root(ir, root, specialization=True)
    functions = variant.evidence["functions"]
    if (len(functions) != 1 or "frozen_slice_id" not in functions[0]
            or not (byte_predicate(variant) or byte_writer(variant))):
        raise ValueError("expected a leaf predicate over byte views, or a leaf that appends one")
    # The frozen predicate must use sources already present in the
    # origin proof. In particular, offline replay never opens an IR path.
    saved = checked_json(path.parent / "Sources.json", receipt["artifacts_sha256"]["Sources.json"])
    source = {}
    for i in syntax.indices(variant.checked_rows):
        if not 0 <= i < len(ir["sources"]) or str(i) not in saved:
            raise ValueError("unarchived specialization source")
        source[i] = saved[str(i)].encode()
        modulecheck.same(digest(source[i]), archive["sources_sha256"][ir["sources"][i]], "source")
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
