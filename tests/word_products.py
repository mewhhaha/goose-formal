"""Both limits of the optimizer's inlined shift-and-add multiplication."""
from copy import deepcopy
import json

from changes import checked_rows, reject_body_uses, reject_ir, reject_stale_source, reject_wasm
from trusted import capture, kernel


def source(folder):
    ir, root, original = checked_rows(folder)
    entry, carry = original.evidence["functions"]
    limit = ["sum", ["literal", 64], ["literal", 1]]
    assert original.reading == "+" and carry["function"] == "opt_add_bits"
    assert entry["loops"] == [{"limit": limit, "loops": [{"callee": carry["root"]}]}]
    assert carry["loops"] == [{"limit": limit, "loops": []}]
    reject_body_uses(folder, 14)

    # Changing a shift count or operator invalidates the checked IR.
    # Other numeric changes can still be read but need different text.
    nodes = ir["nodes"]
    shifts = {n["right"] for n in nodes.values() if n["kind"] == 19 and n["integer"] in (43, 44)}
    body = nodes[nodes[carry["root"]]["right"]]
    loop, = (n for n in kernel.siblings(body["first"], nodes) if n["kind"] == 28)
    zero = nodes[loop["left"]]["right"]
    bad, stale = [], []
    for node in nodes.values():
        if node["kind"] == 19 or node["id"] in shifts:
            bad.append((node, "integer", node["integer"] + 1))
        elif node["kind"] == 12 and node["id"] != zero:
            stale.append((node, "integer", node["integer"] + 1))
    assert len(bad) == 12 and len(stale) == 4
    reject_ir(ir, root, bad, general=True)
    reject_stale_source(folder, ir, root, original, stale)
    reject_stale_source(folder, ir, root, original, [(nodes[zero], "integer", 1)], function=carry["function"])
    return [entry, carry]


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["general"] and "product" in record["claims"] and "partial" not in record
    assert {"total", "compiled"} <= set(record["checks"])
    functions = source(folder)
    proof = (folder / "Proof.bendtt").read_text()

    def audit(rows):
        kernel.exact_checks(proof, record["signature"], record["wasm"], None, None,
                            limits=capture.query_loops(rows))

    audit(functions)
    # A shorter loop and a longer loop both change the machine theorem.
    for index in (0, 1):
        for count in (63, 65):
            changed = deepcopy(functions)
            changed[index]["loops"][0]["limit"][1][1] = count
            try:
                audit(changed)
            except ValueError as exc:
                assert "unexpected Target_3a_execution statement" in str(exc), exc
            else:
                raise AssertionError("an altered round limit reused a multiplication proof")
    reject_wasm(folder, record, [
        ("start above zero", "42002106", "42012106"),
        ("test the factor instead", "20054200510d01", "20044200510d01"),
        ("inspect the next bit", "2005420183", "2005420283"),
        ("add for clear bits", "834200510d00", "834200520d00"),
        ("add the multiplier", "200421080240", "200521080240"),
        ("wrong carry exit test", "20084200510d01", "20084200520d01"),
        ("wrong carry mask", "2008834201", "2008844201"),
        ("shift carry twice", "834201862109", "834202862109"),
        ("union instead of XOR", "2008852107", "2008842107"),
        ("drop the sum", "20032106", "20042106"),
        ("quadruple the factor", "20044201862104", "20044202862104"),
        ("skip the next bit", "20054201882105", "20054202882105"),
        ("return the factor", "200621020c00", "200421020c00"),
    ], "BitMachine.entered")
