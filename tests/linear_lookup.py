"""Exercise lookups through the compiler's nested synthetic-node walk."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import contracts, kernel


def contracts_and_rows(folder):
    ir, root, capture = checked_rows(folder)
    nodes = ir["nodes"]
    children = {nodes[fn["root"]]["symbol"] for fn in capture.evidence["functions"][1:]}
    calls = [node for node in nodes.values() if node["kind"] == 20 and node["symbol"] in children]
    assert len(calls) == 2
    changes = []
    for call in calls:
        arg = nodes[nodes[call["first"]]["next"]]
        changes.extend([(arg, "type_id", 9), (call, "type_id", 4), (arg, "coerced_type", 9)])
    reject_ir(ir, root, changes)

    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()

    def parse(requirement):
        return contracts.parse_contracts(json.dumps([dict(rules[0], requires=requirement), rules[1]]).encode(),
                                         capture.evidence)

    initial = rules[0]["requires"]
    path = initial[1]
    follow = ["follow", *path[1:]]
    for index, wrong in ((1, ["field", "c", "variables"]), (2, "absent"), (2, 7), (3, True),
                         (4, ["bit-set", "kind", 1]), (4, ["bit-set", "flags", 64])):
        query = [*follow]
        query[index] = wrong
        try:
            parse(["negative", query])
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted malformed walk {query}")
    parse(initial).audit(proof, kernel.contract_nat, kernel.constructor)
    for altered in (path, initial[2],
                    json.loads(json.dumps(initial).replace(json.dumps(follow), json.dumps(
                        ["follow", follow[1], "symbol", *follow[3:]]))),
                    json.loads(json.dumps(initial).replace(json.dumps(follow), json.dumps(
                        [*follow[:-1], ["==", "kind", 18]])))):
        value = parse(altered)
        try:
            value.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc)
        else:
            raise AssertionError("altered endpoint contract matched the original theorem")
    print("Rejected six malformed walks and four changed contracts")


def check(folder):
    contracts_and_rows(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    cases = [
        ("terminal name", "421152", "421252"),
        ("symbol column", "41346a", "41246a"),
        ("variable flag", "41d4006a", "41d5006a"),
        ("lookup limit", "42208859", "42208855"),
    ]
    if name == "lin_is_storage_place":
        cases.extend([("member", "421551", "421651"), ("index", "421651", "421751")])
    else:
        cases.append(("missing variable", "2004420059", "2004420055"))
    reject_wasm(folder, record, cases, "observed")
    reject_wasm(folder, record, [
        ("link column", "41246a", "41286a"),
    ], "step", callee="lin_unwrap_synth")
    reject_wasm(folder, record, [
        ("synthetic gate", "421251", "421151"),
    ], "stop", callee="lin_unwrap_synth")
