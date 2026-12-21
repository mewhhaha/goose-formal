"""Check that cc_self_run uses the same selected key in its contract, source and optimized body."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_wasm
from recursive_wasm import reject
from trusted import capture, contracts, kernel, syntax


def selected(call, source, proof):
    outer, *calls = call
    guard = outer["requires"][2][2][2]
    binding = guard[2]
    name, key, cell, check = binding
    assert name == "with-key" and key == "id" and cell == ["cell", ["field", "p", "types"], "id", "element"]
    assert calls[0]["function"] == "cc_self_relative_image" and calls[0]["requires"] == check

    def parse(replacement):
        variant = json.loads(json.dumps(outer))
        variant["requires"][2][2][2][2] = replacement
        return contracts.parse_contracts(json.dumps([variant, *calls]).encode(), source)

    accept = [kernel.contract_nat, kernel.constructor]
    parse(binding).audit(proof, *accept)
    for change, error in [
        ([name, "p", cell, check], "i64 key parameter"),
        ([name, key, [*cell[:2], 0, cell[3]], check], "cell indexed by that key"),
        ([name, key, ["cell", ["field", "p", "nodes"], key, "first"], check], "observed i64 column"),
        ([name, key, cell, key], "Boolean condition"),
    ]:
        reject(error, parse, change)
    # A different i64 field and the original caller key are both well
    # typed, but neither is the predicate in this receipt's proof.
    for change in (check, [name, key, [*cell[:3], "kind"], check]):
        reject("unexpected entry definition", parse(change).audit, proof, *accept)


def check(folder):
    folder = folder if folder.is_dir() else folder.parent
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "cc_self_run" and receipt["verdict"] == kernel.VERDICT
    assert receipt["wasm"]["optimization"] == 2

    def read(name):
        data = (folder / name).read_bytes()
        assert kernel.digest(data) == receipt["artifacts_sha256"][name], name
        return data

    proof = read("Proof.bendtt").decode()
    selected(json.loads(read("contracts.json")), json.loads(read("capture.json")), proof)
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    guard = nodes[nodes[nodes[root]["right"]]["first"]]
    invoke = nodes[nodes[guard["next"]]["first"]]
    arg = nodes[invoke["first"]]
    field = nodes[arg["next"]]
    index = nodes[nodes[field["left"]]["right"]]
    assert index["kind"] == 17 and field["kind"] == 21 and index["type_id"] == field["type_id"] == 5
    # Forward the parent id unchanged. The call is well typed and the
    # projection succeeds, but both independent bindings must reject it.
    sources = {int(k): v.encode() for k, v in json.loads(read("Sources.json")).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    arg["next"] = index["id"]
    variant = capture.capture_root(ir, root)
    quote = variant.modules()["Capture.bend"]
    assert quote != body.modules()["Capture.bend"]
    reject("captured tree differs", kernel.audit_tree, proof, quote, variant.evidence["functions"])
    reject("differs from checked syntax", syntax.check_syntax, variant.evidence, variant.checked_rows, sources)
    print("Checked the selected key in the actual caller, its entry and the guarded callee")
    reject_wasm(folder, receipt, [
        ("different grow mode", "290300420352", "290300420252"),
        ("count instead of element", "41b40110fd1741086a410810fd17", "41b40110fd1741106a410810fd17"),
    ], goal="RunMachineCode.execute", isolated=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
