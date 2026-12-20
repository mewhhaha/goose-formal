"""Check independent source, byte, ABI and nested-query bindings for cc_needs_clone."""
import copy
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from recursive_wasm import reject
from trusted import capture, contracts, kernel
from trusted.layout import audit_layout


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        member, = (f for f in members if f["function"] == "cc_needs_clone")
        folder /= f"function-{member['root']}"
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source = json.loads((folder / "capture.json").read_bytes())
    code = (folder / "Module.wasm").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    assert receipt["function"] == "cc_needs_clone"
    challenge(receipt["wasm"], receipt["signature"], source, code, proof)
    conditions(json.loads((folder / "contracts.json").read_bytes()), source)
    statements(receipt, source, proof, contracts.read_contracts(folder / "contracts.json", source))


def statements(receipt, source, proof, rules):
    """Bind depth, the two inner budgets and the outer tables at every theorem."""
    bound = capture.walk_parameter(source["functions"][0])

    def audit(book):
        return kernel.exact_checks(book, receipt["signature"], receipt["wasm"], rules, None, bound)

    checked = audit(proof)
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        expected = f"{label} : {checked[name]} ="
        for old, new in (("Target_3a_inputs x0 x1 x2 x3 ", "Target_3a_inputs x0 x1 x2 x2 "),
                         ("Semantics_3a_rows x1", "Semantics_3a_rows x0"),
                         ("Semantics_3a_rows x0", "Semantics_3a_rows x1"),
                         ("Target_3a_recursion +x1 ", "Target_3a_recursion +x0 "),
                         ("Semantics_3a_blank)) x0)", "Semantics_3a_blank)) x1)")):
            assert expected.count(old) == 1, (label, old)
            reject(f"unexpected {label} statement", audit, proof.replace(expected, expected.replace(old, new)))
    print("Rejected 15 altered depth, budget and receiver terms in the clone statements")


def conditions(rules, source):
    contracts.parse_contracts(json.dumps(rules).encode(), source)
    for j, value, why in ((4, "type_id", "distinct signed depth"), (4, "p", "distinct signed depth"),
                          (9, ["tuple", 9, "first"], "distinct tuple"),
                          (10, ["owners", 3, 3], "distinct owner"), (10, ["owners", 1, 4], "distinct owner")):
        changed = copy.deepcopy(rules)
        clone, = (rule["requires"] for rule in changed if rule["function"] == "cc_needs_clone")
        clone[j] = value
        reject(why, contracts.parse_contracts, json.dumps(changed).encode(), source)
    print("Rejected five inconsistent depth, tuple and owner contracts")


def challenge(target, signature, source, code, proof):
    root = target["function_index"]
    fold, image = target["nested"]
    names = {f["name"]: f["function_index"] for f in target["callees"]}
    assert target["recursive"] and target["calls"].count([root, 3]) == 4
    assert (fold, image) == (names["cc_size_class"], names["cc_image_fields"])
    assert target["calls"].count([names["cc_image_type"], 2]) == 1
    audit_layout(code, target, source["functions"])
    args = (proof, signature, source, "cc_needs_clone")
    kernel.audit_inputs(*args, target)
    kernel.audit_encoding(proof, code, target)
    kernel.audit_links(proof, code, target)
    for ids in ([image, fold], [fold], [image], []):
        reject("nested query", kernel.audit_inputs, *args, {**target, "nested": ids})
    for label, why in (("recursion", "back-reference"), ("backedge", "field-loop"),
                       ("direct", "non-loop"), (f"return{fold}", "nested"), (f"direct{image}", "nested")):
        changed = proof.replace(f"Target_3a_{label} :", "other :")
        reject(why, kernel.audit_links, changed, code, target)
    for j, (index, _) in enumerate(target["calls"]):
        if index == root:
            calls = target["calls"].copy()
            calls[j] = [root, 2]
            reject("recursive function binding", kernel.audit_links, proof, code, {**target, "calls": calls})

    # Redirect each loop's backedge to the enclosing exit in a type-correct
    # copy. Check both the exact quotation and the independent loop walk.
    start, end = target["instruction_offset"], target["end_offset"]
    backedge = bytes.fromhex("0c000b0b")
    pieces = code[start:end].split(backedge)
    assert len(pieces) == 4
    for i in range(3):
        body = pieces[0] + b"".join((bytes.fromhex("0c010b0b") if i == j else backedge) + part
                                     for j, part in enumerate(pieces[1:]))
        altered = code[:start] + body + code[end:]
        subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                       input=altered, check=True, timeout=30)
        reject("instructions differ", kernel.audit_encoding, proof, altered, target)
        reject("missing aggregate backedge", kernel.audit_links, proof, altered, target)
    print("Rejected three changed backedges and thirteen altered clone and nested bindings")


if __name__ == "__main__":
    check(sys.argv[1])
