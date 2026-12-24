"""Check both sides of the staged record update against the linked instructions."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if receipt["function"] == "cache_sp_bytes":
        check_bytes(folder, receipt)
        return
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    adds = [n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 26]
    if receipt["function"] != "cache_sip_round":
        xors = [n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 33]
        assert len(xors) == 2 and len(adds) == 5
        reject_ir(ir, root, [
            (xors[0], "integer", 26), (xors[1], "symbol", 0),
            (nodes[xors[0]["right"]], "type_id", 5), (nodes[xors[1]["left"]], "type_id", 8),
        ])
        if receipt["function"] == "cache_sp_u8":
            reject_wasm(folder, receipt, [("byte marker", "4280027c2108", "4281027c2108")], "begin")
        else:
            reject_wasm(folder, receipt, [("wrong input field", "41186a410810fd17220a", "41106a410810fd17220a")], "prefix")
            reject_wasm(folder, receipt, [("missing counter increment", "42017c2102", "42007c2102")], "finish")
        return
    assert len(adds) == 4
    reject_ir(ir, root, [
        (adds[0], "integer", 33), (adds[-1], "symbol", 0),
        (nodes[adds[0]["right"]], "type_id", 5), (nodes[adds[-1]["left"]], "type_id", 8),
    ])
    reject_wasm(folder, receipt, [("first rotation", "420d86", "420c86")], "first")
    reject_wasm(folder, receipt, [("second pair rotation", "421586", "421686")], "finish")


def check_bytes(folder, receipt):
    """Reject a changed block traversal, byte order, tail and state writeback."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    blocks, tail = sorted((n for n in nodes.values() if n["kind"] == 28), key=lambda n: n["id"])

    def last(loop):
        node = nodes[nodes[loop["right"]]["first"]]
        while node["next"] >= 0:
            node = nodes[node["next"]]
        return node

    changes = []
    for loop in (blocks, tail):
        test = nodes[loop["left"]]
        cursor = last(loop)
        assert cursor["integer"] == 26
        changes += [
            (loop, "third", loop["left"]), (loop, "type_id", 5), (loop, "coerced_type", 5),
            (test, "type_id", 5), (nodes[test["left"]], "type_id", 8), (nodes[loop["right"]], "type_id", 5),
            (cursor, "symbol", 0), (cursor, "type_id", 5), (nodes[cursor["left"]], "type_id", 8),
        ]
    word = nodes[nodes[tail["right"]]["first"]]
    assert word["integer"] == 32
    changes += [(word, "symbol", 0), (nodes[word["left"]], "type_id", 5), (nodes[word["right"]], "type_id", 5)]
    store = nodes[blocks["next"]]
    changes += [(nodes[store["left"]], "type_id", 5), (nodes[store["right"]], "type_id", 8)]
    reject_ir(ir, root, changes)
    # The lemmas about the sponge run a fixed copy of this body. The proof
    # compares the compiled code with that copy in one place.
    for label, before, after in [
        ("block stride", "200742087c2107", "200742107c2107"),
        ("byte order", "42088684", "42108684"),
        ("block bound", "20072014550d01", "20072014590d01"),
        ("tail predicate", "20072001422088590d00", "20072001422088550d00"),
        ("tail shift", "200342087c2103", "200342107c2103"),
        ("state writeback", "20042102", "20052102"),
    ]:
        reject_wasm(folder, receipt, [(label, before, after)], "shell", isolated=True)
