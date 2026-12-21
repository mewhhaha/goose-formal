"""Challenge the three recursive width sites and both embedded query bindings."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from recursive_wasm import aggregate_calls, reject
from trusted import kernel
from trusted.layout import audit_layout


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        member, = (f for f in members if f["function"] == "cc_region_width")
        folder /= f"function-{member['root']}"
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source = json.loads((folder / "capture.json").read_bytes())
    code = (folder / "Module.wasm").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    assert receipt["function"] == "cc_region_width"
    challenge(receipt["wasm"], receipt["signature"], source, code, proof)


def challenge(target, signature, source, code, proof):
    root = target["function_index"]
    fold, image = target["nested"]
    names = {f["name"]: f["function_index"] for f in target["callees"]}
    assert target["recursive"] and target["calls"].count([root, 2]) == 3
    assert (fold, image) == (names["cc_size_class"], names["cc_image_fields"])
    assert target["calls"].count([names["cc_image_type"], 2]) == 1
    audit_layout(code, target, source["functions"])
    args = (proof, signature, source, "cc_region_width")
    kernel.audit_inputs(*args, target)
    kernel.audit_encoding(proof, code, target)
    kernel.audit_links(proof, code, target)
    aggregate_calls(target, code, proof, depth=False)
    for ids in ([image, fold], [fold], [image], []):
        reject("nested query", kernel.audit_inputs, *args, {**target, "nested": ids})
    for label, why in (("recursion", "back-reference"), ("backedge", "field-loop"),
                       (f"return{fold}", "nested"), (f"direct{image}", "nested")):
        changed = proof.replace(f"Target_3a_{label} :", "other :")
        reject(why, kernel.audit_links, changed, code, target)

    def call(index):
        assert 128 <= index < 16384
        return bytes([16, (index & 127) | 128, index >> 7])

    start, end = target["instruction_offset"], target["end_offset"]
    # The size query has exactly the same Wasm signature as the width
    # query. The enclosing break label is also a valid branch target.
    for before, after, why in [(call(root), call(fold), "one recursive child"),
                               (bytes.fromhex("0c000b0b"), bytes.fromhex("0c010b0b"), "missing aggregate backedge")]:
        pieces = code[start:end].split(before)
        assert len(pieces) == 4
        for i in range(3):
            body = pieces[0] + b"".join((after if i == j else before) + part
                                         for j, part in enumerate(pieces[1:]))
            altered = code[:start] + body + code[end:]
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=altered, check=True, timeout=30)
            reject("instructions differ", kernel.audit_encoding, proof, altered, target)
            reject(why, kernel.audit_links, proof, altered, target)
    print("Rejected six type-correct width call and branch changes and eight altered query bindings")


if __name__ == "__main__":
    check(sys.argv[1])
