"""Check callers that write consecutive instructions through one record."""
import copy
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel
from changes import checked_rows, reject_ir, reject_wasm

# Each group changes instructions of the caller and names the lemma that
# has to fail. The callees and all other bytes stay as compiled.
CASES = {
    "cg_wire_advance": {
        "first": [("write before the read", "200110e50e", "200110e60e"), ("read another register", "200110e50e", "200210e50e")],
        "second": [("constant into the locals", "41056a410410fd17410410fd17280200200210ea0e", "41096a410410fd17410410fd17280200200210ea0e"),
                   ("constant from the register", "200210ea0e", "200110ea0e")],
        "third": [("another operation", "42ea0010eb0e", "42eb0010eb0e"),
                  ("operation into the locals", "41056a410410fd17410410fd1728020042ea00", "41096a410410fd17410410fd1728020042ea00")],
        "fourth": [("read instead of the write", "200110e60e", "200110e50e"), ("write another register", "200110e60e", "200210e60e")],
    },
    "cg_sp_node_ptr": {
        "first": [("operands exchanged", "200110e50e", "200210e50e")],
        "second": [("second operand from the first", "200210e50e", "200110e50e")],
        "third": [("another scale", "4109210a", "4108210a"), ("scale opcode", "4186012105", "4187012105"),
                  ("wrap opcode", "41a7012106", "41a8012106"), ("another operation", "42ea0010eb0e", "42eb0010eb0e"),
                  ("shift into the locals", "41056a410410fd17410410fd17280200210442", "41096a410410fd17410410fd17280200210442")],
    },
}


def reject(why, action):
    try:
        action()
    except (ValueError, KeyError) as exc:
        assert why in str(exc), exc
    else:
        raise AssertionError(f"accepted {why}")


def statements(ir, root):
    nodes = capture.ReadTable(ir["nodes"])
    return list(capture.chain(nodes, nodes[nodes[root]["right"]]["first"]))


def sources(ir, root, body):
    """No write may go to another record or field, and none may use another function."""
    nodes = ir["nodes"]
    fields = body.projected["fields"]
    code, events = fields[body.emission["code"]], fields[body.emission["events"]]
    assert body.stores == [] and body.revision is None and body.receiver is None
    calls = statements(ir, root)
    logged = "record" if body.emission.get("procedure") else "events"
    roles = {"cg_get": logged, "cg_set": logged, "wa_const": "constant", "wb_i64": "constant", "wa_add": "constant"}
    assert [item["kind"] for item in body.emission["calls"]] == [roles.get(name(ir, call), "bytes") for call in calls]
    changes = []
    for call, item in zip(calls, body.emission["calls"], strict=True):
        target = nodes[call["first"]]
        if item["kind"] == logged:
            operand = nodes[target["next"]]
            changes += [(target, "symbol", operand["symbol"]), (operand, "symbol", target["symbol"]),
                        (call, "next", calls[0]["id"])]
        else:
            assert target["symbol"] == code
            # Another byte buffer of the same record has the same type.
            changes += [(target, "symbol", events), (target, "symbol", fields[1]), (target, "left", target["id"])]
    reject_ir(ir, root, changes)


def name(ir, call):
    callee = next(s for s in ir["symbols"].values() if s["id"] == call["symbol"])["node"]
    return ir["tokens"][ir["nodes"][callee]["token"]]["text"]


def reordered(folder, ir, root):
    """Exchanged statements give another tree, which the proved law does not describe."""
    nodes = ir["nodes"]
    before = capture.capture_root(ir, root).definitions
    calls = statements(ir, root)
    block = nodes[nodes[root]["right"]]
    first, second, third = calls[:3]
    links = block["first"], first["next"], second["next"]
    block["first"], second["next"], first["next"] = second["id"], first["id"], third["id"]
    assert capture.capture_root(ir, root).definitions != before
    block["first"], first["next"], second["next"] = links
    assert capture.capture_root(ir, root).definitions == before


def long_sequence(folder):
    """The seven instructions use procedure proofs when checked on their own."""
    ir, root, body = checked_rows(folder)
    assert body.emission["procedure"] and len(body.emission["calls"]) == 7
    sources(ir, root, body)
    reordered(folder, ir, root)
    # Its first six calls still fit the direct sequence rule.
    calls = statements(ir, root)
    ir["nodes"][calls[-2]["id"]]["next"] = -1
    shorter = capture.capture_root(ir, root)
    assert "procedure" not in shorter.emission and len(shorter.emission["calls"]) == 6
    sources(ir, root, shorter)


def audited(folder, receipt):
    """The audit derives each role from the captured declarations."""
    evidence = json.loads((folder / "capture.json").read_bytes())
    target = receipt["wasm"]

    def audit(evidence, target):
        root = evidence["functions"][0]
        fields = root["projected"]["observed"]
        kernel.audit_emission_calls(evidence, root, root["emission"], [(0, fields)], fields, target)
    audit(evidence, target)
    calls = evidence["functions"][0]["emission"]["calls"]
    plain = next(i for i, c in enumerate(calls) if c["kind"] != "events")
    logged = next(i for i, c in enumerate(calls) if c["kind"] == "events")
    for at, key, value, why in [
        (plain, "kind", "events", "wrong destination"), (plain, "function", 0, "invalid call"),
        (plain, "function", calls[logged]["function"], "wrong destination"),
        (logged, "kind", "bytes", "wrong destination"), (logged, "fields", [1, 2], "wrong destination"),
        (logged, "fields", calls[logged]["fields"][::-1], "wrong destination"),
        (logged, "function", calls[plain]["function"], "wrong destination"),
    ]:
        changed = copy.deepcopy(evidence)
        changed["functions"][0]["emission"]["calls"][at][key] = value
        reject(why, lambda: audit(changed, target))
    for path, value, why in [
        (("emission", "code"), 0, "invalid instruction sequence"), (("emission", "events"), 2, "invalid instruction sequence"),
        (("emission", "allocates"), True, "invalid instruction sequence"), (("emission", "calls"), [], "invalid instruction sequence"),
        (("append_count",), 1, "wrong event count"),
    ]:
        changed = copy.deepcopy(evidence)
        entry = changed["functions"][0]
        for key in path[:-1]:
            entry = entry[key]
        entry[path[-1]] = value
        reject(why, lambda: audit(changed, target))
    sites = target["emission_sites"]
    event = next(i for i, s in enumerate(sites) if s["kind"] == "events")
    other = next(i for i, s in enumerate(sites) if s["kind"] != "events")
    for at, key, value in [(event, "fields", [0, 4, 9, 115]), (event, "room", 12), (event, "kind", "bytes"),
                           (other, "room", 0), (other, "room", 13), (other, "kind", "events")]:
        changed = copy.deepcopy(target)
        changed["emission_sites"][at][key] = value
        reject("wrong callee role", lambda: audit(evidence, changed))
    for key, value in [("spare_bytes", 12 * len(calls) + 1), ("spare_bytes", len(calls) - 1), ("emission_sites", []),
                       ("emission_sites", sites[::-1]), ("spare_lengths", [1]), ("reserved_local_bytes", 8)]:
        reject("invalid reservation", lambda: audit(evidence, {**target, key: value}))
    # One callee may use fewer fields, emit a lone opcode, or add an opcode
    # to its constant. The site must still agree with one of the calls.
    changed, shorter = copy.deepcopy(evidence), copy.deepcopy(target)
    item, site = changed["functions"][0]["emission"]["calls"][logged], shorter["emission_sites"][event]
    item["fields"], site["fields"], site["room"] = item["fields"][:3], site["fields"][:3], 1
    shorter["emission_sites"][other]["room"] = 12
    audit(changed, shorter)
    reject("wrong callee role", lambda: audit(evidence, shorter))
    print("Rejected changed roles, fields and reservations")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    ir, root, body = checked_rows(folder)
    sources(ir, root, body)
    reordered(folder, ir, root)
    audited(folder, receipt)
    subprocess.run(["node", Path(__file__).with_name("emission_calls.mjs"), folder], check=True)
    for goal, cases in CASES[receipt["function"]].items():
        reject_wasm(folder, receipt, cases, goal)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]).resolve().parent if sys.argv[1].endswith(".json") else Path(sys.argv[1]).resolve())
