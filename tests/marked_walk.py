"""Prove the marked walk, the cached recursive query and its caller, then reject changes to its rows, bindings and code."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from table_roles import reject_bindings
from trusted import kernel

ROOT = Path(__file__).resolve().parents[1]
CHANGES = {
    "put": [("write the key", "41086a", "41006a")],
    "mark": [("store another mark", "42012105", "42022105")],
    "mark_chain": [
        ("store another mark", "42012107", "42022107"),
        ("mark the key", "41086a2104", "41006a2104"),
        ("compare another width", "2008420151", "2008420051"),
        ("skip the hit", "2003450d00", "2003450d01"),
        ("wrong answer at a hit", "410021020c03", "410121020c03"),
        ("follow the key", "41086a29030021060c00", "41006a29030021060c00"),
        ("lose the back edge", "21060c000b0b", "21060c010b0b"),
    ],
    "remember": [
        ("store another answer", "2004450d0042022106", "2004450d0042012106"),
        ("write the key", "41086a2105", "41006a2105"),
        ("store the row number", "200510102006370300", "200510102007370300"),
    ],
}
# The code before the call, the call itself and the write after it.
CLOSED = {
    "entered": [
        ("test the key", "41086a29030021060240", "41006a29030021060240"),
        ("misread a cached answer", "200642025121020c01", "200642015121020c01"),
        ("store another answer without a tail", "4201210842022108", "4201210842012108"),
        ("read another link", "41086a29030021062000", "41006a29030021062000"),
    ],
    "called": [
        ("call on its own row", "20002006100b0b", "20002001100b0b"),
        ("another answer at a negative link", "53047f410105", "53047f410005"),
    ],
    "store": [
        ("store another answer", "2005450d0042022106", "2005450d0042012106"),
        ("write the key", "41086a210320031010", "41006a210320031010"),
        ("store the row number", "200310102006370300", "200310102007370300"),
    ],
}

# The caller asks once more after a no.
EITHER = [
    ("ask the first question again", "20002002100b", "20002001100b"),
    ("another answer after a yes", "047f410105", "047f410005"),
    ("answer before the second question", "20002001100b047f", "20002002100b047f"),
]


def reject_rows(folder):
    """Break the order of mark, test and link, or the receiver each one uses."""
    ir, root, captured = checked_rows(folder)
    entry = captured.evidence["functions"][0]
    assert entry["walk"] == [0, 0] and "receiver_walk" in entry
    nodes = ir["nodes"]
    loop = nodes[entry["receiver_walk"]["loop"]]
    guard = nodes[nodes[loop["right"]]["first"]]
    step = nodes[guard["next"]]
    call, link = nodes[guard["left"]], nodes[step["right"]]
    receiver = nodes[call["first"]]
    cursor = nodes[receiver["next"]]
    index = nodes[link["left"]]
    table = nodes[nodes[index["left"]]["left"]]
    reject_ir(ir, root, [
        (guard, "next", -1),  # no step
        (step, "next", guard["id"]),
        (step, "integer", 37),
        (receiver, "symbol", cursor["symbol"]),
        (cursor, "type_id", receiver["type_id"]),
        (nodes[step["left"]], "symbol", receiver["symbol"]),
        (nodes[index["right"]], "symbol", receiver["symbol"]),
        (table, "type_id", link["type_id"]),
    ])


def reject_tail(folder, record):
    """Break the recursive argument or write its answer from another place."""
    ir, root, captured = checked_rows(folder)
    entry = captured.evidence["functions"][0]
    assert entry["walk"] == [0, 0] and entry["revision"] == 1
    nodes = ir["nodes"]
    child = nodes[entry["descent_query"]["target"]]
    either, = [n for n in nodes.values() if n["right"] == child["id"]]
    setter, = [n for n in nodes.values() if n["kind"] == 20 and n["id"] != child["id"]
               and nodes[nodes[nodes[n["first"]]["next"]]["next"]] is either]
    result, = [n for n in nodes.values() if n["kind"] == 33 and n["first"] == setter["id"]]
    receiver = nodes[setter["first"]]
    key = nodes[receiver["next"]]
    owner = nodes[child["first"]]
    tail = nodes[owner["next"]]
    reject_ir(ir, root, [
        (result, "kind", 34), (setter, "type_id", 5), (setter, "symbol", child["symbol"]),
        (receiver, "symbol", key["symbol"]), (key, "next", -1), (either, "integer", 52),
        (child, "type_id", 5), (child, "symbol", setter["symbol"]), (owner, "symbol", key["symbol"]),
        (owner, "next", -1), (tail, "symbol", owner["symbol"]),
    ])
    # The receipt has to say that the body calls itself with a new receiver.
    # A callee that is not part of the runtime could be a query with a loop.
    callees = [{k: v for k, v in callee.items() if k != "runtime"} for callee in record["wasm"]["callees"]]
    reject_receipt(folder, record, [
        ("descent", None), ("descent", False), ("recursive", None), ("cursor", True), ("nested", []),
        ("callees", callees)])


def reject_caller(folder, record):
    """The receipt has to name the recursion that the body calls."""
    wasm = record["wasm"]
    closed, = wasm["nested"]
    helper, = [c["function_index"] for c in wasm["callees"] if c.get("runtime")]
    assert wasm["leaves"] == wasm["cursors"] == wasm["wrappers"] == []
    reject_receipt(folder, record, [
        ("nested", None), ("nested", []), ("nested", [helper]), ("nested", [closed, helper]), ("leaves", None),
        ("leaves", [closed]), ("cursors", [closed]), ("wrappers", [closed]), ("cursor", True), ("descent", True),
        ("recursive", True), ("callees", [c for c in wasm["callees"] if c["function_index"] != closed])])


def reject_receipt(folder, record, changes):
    for field, value in changes:
        target = {k: v for k, v in record["wasm"].items() if k != field}
        if value is not None:
            target[field] = value
        try:
            kernel.audit(folder, target, record["signature"], record["function"], record["contracts"])
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {field}={value} in the receipt")
    print("Rejected", len(changes), "changes to the binding of", record["function"])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    if name == "mark_chain":
        reject_rows(folder)
        reject_bindings(folder, record)
    if name == "closed":
        reject_tail(folder, record)
        reject_bindings(folder, record)
    if name == "either":
        reject_caller(folder, record)
    subprocess.run(["node", ROOT / "tests/marked_walk.mjs", folder], check=True)
    if name == "closed":
        for lemma, cases in CLOSED.items():
            reject_wasm(folder, record, cases, lemma)
        return
    if name == "either":
        reject_wasm(folder, record, EITHER, "linked")
        # The proof covers the recursion that this caller holds, too.
        reject_wasm(folder, record, CLOSED["called"], "called", "closed")
        return
    lemma = {"mark_chain": "simulate", "remember": "execution"}.get(name, "Target.execution")
    reject_wasm(folder, record, CHANGES[name], lemma)


def verify():
    for source, plan in (("walk.goose", "plan.json"), ("tail.goose", "tail-plan.json")):
        verify_module(source, plan)


def verify_module(name, plan):
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/receiver_walk"
    output = subprocess.check_output(
        [cli, "batch", source / name, source / plan, "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")


if __name__ == "__main__":
    verify()
