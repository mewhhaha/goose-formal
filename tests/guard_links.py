"""Check the guarded scan's optimized body, traversal bounds and fold binding."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from recursive_wasm import reject
from trusted import capture, kernel
from trusted.layout import audit_layout


def check(path):
    folder = path if path.is_dir() else path.parent
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] in ("cc_self_relative_image", "cc_self_run", "cc_run_reference", "cc_stage_kind")
    assert record["verdict"] == kernel.VERDICT

    def artifact(name):
        data = (folder / name).read_bytes()
        assert kernel.digest(data) == record["artifacts_sha256"][name], name
        return data

    target = record["wasm"]
    wrapper = record["function"] != "cc_self_relative_image"
    assert target["optimization"] == 2 and (target["scan"] != target["function_index"]) == wrapper
    label = f"callee{target['scan']}" if wrapper else "code"
    module = artifact("Module.wasm")
    source = json.loads(artifact("capture.json"))
    proof = artifact("Proof.bendtt").decode()
    functions = source["functions"]
    root = functions[0]
    scan, = [f for f in functions if f["function"] == "cc_self_relative_image"]
    assert (scan is root) == (not wrapper)
    fold, = target["nested"]
    resolver, = [c["function_index"] for c in target["callees"] if c.get("runtime")]
    audit_layout(module, target, functions)
    kernel.audit_links(proof, module, target)

    # The size fold belongs to a nested query, never the enclosing walk.
    nested, = [f["fold"] for f in functions if "fold" in f]
    reject("recursive caller of a guarded scan", audit_layout, module, target,
           [{**root, "fold": nested}, *functions[1:]])
    reject("recursive caller of a guarded scan", kernel.audit_links, proof, module,
           {**target, "recursive": True})

    # A valid loop in a different body cannot stand for this traversal.
    for index in (resolver, fold):
        reject("saved scan differs", audit_layout, module, {**target, "scan": index}, functions)
        theorem = "Target_3a_scan__loop : {(Wasm_3a_looping Target_3a_" + label + ")"
        assert proof.count(theorem) == 1
        changed = proof.replace(theorem, theorem.replace(f"Target_3a_{label}", f"Target_3a_callee{index}"))
        reject("missing guarded scan loop", kernel.audit_links, changed, module, target)

    # No implicit shared state between the owner, result and scan locals.
    plan = scan["guarded_scan"]
    for slot in (*scan["slots"], plan["owner"], plan["result"], *plan["slots"]):
        bad = {**scan, "guarded_scan": {**plan, "state": slot}}
        reject("invalid guarded scan locals", audit_layout, module, target,
               [bad if f is scan else f for f in functions])
    if wrapper:
        reject("saved scan differs", audit_layout, module, {**target, "scan": target["function_index"]}, functions)
        for key, value in (("revision", scan["walk"][1]), ("walk", root["walk"])):
            reject("guarded scan receiver", audit_layout, module, target,
                   [{**f, key: value} if f is scan else f for f in functions])

    rules = kernel.read_contracts(folder / "contracts.json", source)
    bound = capture.walk_parameter(root)

    def statements(book):
        return kernel.exact_checks(book, record["signature"], target, rules, None, bound)

    checks = statements(proof)
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        before = f"{label} : {checks[name]} ="
        # Depth, unrolled child field visits and caller visits are distinct.
        for old, new in (("Semantics_3a_rows x1", "Semantics_3a_rows x0"),
                         ("Semantics_3a_rows x0", "Semantics_3a_rows x1"),
                         ("Semantics_3a_blank)) x0)", "Semantics_3a_blank)) x1)"),
                         ("+Target_3a_queries ", "Target_3a_queries ")):
            assert before.count(old) == 1, (label, old)
            reject(f"unexpected {label} statement", statements, proof.replace(before, before.replace(old, new)))
    print("Verified the optimized scan binding and rejected altered loop, slot and bound evidence")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    check(parser.parse_args().path)
