"""Generate one Bend obligation for each distinct concrete ABI comparison."""

from .capture import row
from .kernel import vector

PRIMITIVES = ("GoFlag", "GoS8", "GoS16", "GoS32", "GoS64", "GoU8", "GoU16", "GoU32", "GoU64", "GoFloat", "GoDouble")
CONSTRUCTORS = {5: "GoArray", 6: "GoSlice", 7: "GoReference", 8: "GoRecord"}
SLOTS = {0x7f: "WI32", 0x7e: "WI64", 0x7d: "WF32", 0x7c: "WF64"}


def source_type(types, node):
    ty = row(types, node["type_id"])
    if 1 <= ty["id"] <= len(PRIMITIVES):
        return PRIMITIVES[ty["id"] - 1]
    return CONSTRUCTORS[ty["kind"]]


def group(functions):
    # Quote both sides separately. Never manufacture the target lists
    # by applying the Python lowering rule to the parameter types.
    groups = {}
    for root, item in functions.items():
        key = (tuple(item["source_parameters"]), tuple(item["source_results"]),
               tuple(SLOTS[x] for x in bytes.fromhex(item["parameters"])),
               tuple(SLOTS[x] for x in bytes.fromhex(item["results"])))
        groups.setdefault(key, []).append(root)
    return groups


def proofs(groups):
    if not groups:
        raise ValueError("no Wasm signatures to prove")
    lines = ["import Base", "import ./Abi.bend as A", ""]
    for i, shape in enumerate(groups):
        params = ["[" + ",".join("A." + t + "{}" for t in items) + "]" for items in shape]
        lines.extend([f"def signature{i}() -> A.Agreement({','.join(params)}):", "  ({==},{==})", ""])
    return "\n".join(lines)


def audit(groups, proof):
    statements = {s for s in proof.read_text().splitlines() if s.startswith("signature")}
    for i, shape in enumerate(groups):
        params = [vector(f"(.Abi_3a_{t}, ())" for t in items) for items in shape]
        args, results, inputs, outputs = params
        expected = f"signature{i} : (Abi_3a_Agreement {args} +{results} {inputs} {outputs}) ="
        if expected not in statements:
            raise ValueError(f"wrong source or Wasm signature in BendTT for signature{i}")
