"""Check the cached predicate, traversal and update on the compiler itself."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from table_roles import reject_bindings
from trusted import contracts, kernel


def rows(folder):
    ir, root, capture = checked_rows(folder)
    nodes = ir["nodes"]
    assert capture.evidence["functions"][0]["walk"] == [0, 4]
    assert capture.revision == 5
    loop, = [n for n in nodes.values() if n["kind"] == 28]
    condition = nodes[loop["left"]]
    advance = nodes[nodes[nodes[loop["right"]]["first"]]["next"]]
    link = nodes[advance["right"]]
    assert ir["tokens"][link["token"]]["text"] == "next"
    changes = [(condition, "type_id", 5), (nodes[condition["left"]], "type_id", 4),
               (link, "type_id", 5), (nodes[link["left"]], "type_id", 4)]
    setters = [n for n in nodes.values() if n["kind"] == 20 and ir["tokens"][n["token"]]["text"] == "cg_memo_set"]
    assert len(setters) == 3
    for call in setters:
        owner = nodes[call["first"]]
        index = nodes[owner["next"]]
        slot = nodes[index["next"]]
        value = nodes[slot["next"]]
        changes.extend([(owner, "type_id", 5), (index, "type_id", 4),
                        (slot, "type_id", 4), (value, "type_id", 5)])
    reject_ir(ir, root, changes)

    # Authenticate the sentinel, link and start against the exported proof.
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"][2][2][2][2]
    assert path[0] == "acyclic" and path[4] is True
    for k, wrong in [(2, "type_id"), (3, "id"), (4, ["==", "kind", 5])]:
        old = path[k]
        path[k] = wrong
        req = contracts.parse_contracts(json.dumps(rules).encode(), capture.evidence)
        path[k] = old
        try:
            req.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc)
        else:
            raise AssertionError(f"accepted altered walk {wrong}")
    print("Rejected three changes to the field-chain contract")


def mutations(folder, record):
    reject_wasm(folder, record, [
        ("guard on small IDs", "420d5304", "420c5304"),
        ("read the cached tag", "20094210872006", "2009420f872006"),
        ("first field column", "41206a410810fd17410810fd172903002106", "41186a410810fd17410810fd172903002106"),
    ], "enter")
    reject_wasm(folder, record, [
        ("break at index zero", "20064200530d01", "20064200570d01"),
        ("skip the other fields", "4280802083420051", "4280802083420052"),
        ("wrong memo slot on true", "42004101109f13", "42014101109f13"),
        ("advance by left", "41206a410410fd17410410fd17280200ac2106", "41246a410410fd17410410fd17280200ac2106"),
    ], "turn")
    reject_wasm(folder, record, [
        ("accept another storage", "420151047f", "420251047f"),
    ], "turn", callee="cg_encoded_scalar")
    reject_wasm(folder, record, [
        ("change the root flag", "428080808080800283420052", "428080808080800283420051"),
    ], "enter", callee="root_struct_type")
    reject_wasm(folder, record, [
        ("lose the stored result", "420321080b", "420121080b"),
    ], "call", callee="cg_memo_set")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    rows(folder)
    reject_bindings(folder, record)
    mutations(folder, record)
