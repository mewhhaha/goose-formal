"""Changed evidence, inputs and code of a growing array passed by reference."""
import copy
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel

CASES = [
    ("zero is no set", "2001420057047f", "2001420053047f"),
    ("one past the end", "42208853", "42208857"),
    ("length half", "42208853", "42188853"),
    ("cleared mark", "2d0000410047", "2d0000410046"),
    ("released array", "0b42208853047f2000411810fd172204280214", "0b42208853047f2000411810fd172204280210"),
]


def rejected(call, label):
    try:
        call()
    except ValueError:
        return
    raise AssertionError(f"accepted {label}")


def evidence(folder, record):
    data = json.loads((folder / "capture.json").read_bytes())
    argument = record["signature"]["projected"]
    assert kernel.projected_fields(data, argument) == argument["observed"]
    rejected(lambda: kernel.projected_fields(data, argument, stored=0), "a write through a read-only array")

    changes = [
        ("id", 5), ("element", 5), ("bytes", 32), ("name", "u8[>..]&"), ("sizes", [16]), ("fields", [6]),
        (("observed", 0, "offset"), 4), (("observed", 0, "ordinal"), 1), (("observed", 0, "name"), "data"),
        (("observed", 0, "table", "stride"), 8), (("observed", 0, "table", "row"), 5),
        (("observed", 0, "table", "mode"), "slice"),
    ]
    for path, wrong in changes:
        other = copy.deepcopy(argument)
        *path, key = path if isinstance(path, tuple) else (path,)
        place = other
        for step in path:
            place = place[step]
        assert place[key] != wrong
        place[key] = wrong
        rejected(lambda: kernel.projected_fields(data, other), f"changed {key}")

    ref, array = argument["id"], argument["element"]
    components = [(ref, "flags", 1), (ref, "size", 24), (ref, "kind", 5), (array, "size", 16),
                  (array, "kind", 6), (array, "element", 5)]
    for ty, key, wrong in components:
        other = copy.deepcopy(data)
        item, = (row for row in other["components"] if row["id"] == ty)
        assert item[key] != wrong
        item[key] = wrong
        rejected(lambda: kernel.projected_fields(other, argument), f"type {ty} with {key} {wrong}")
    print("Rejected", len(changes) + len(components) + 1, "changes to the array argument")

    # The array is the whole pointee, so its header sits at offset zero.
    proof = (folder / "Proof.bendtt").read_text()
    args = record["signature"], data, record["function"], record["wasm"]
    kernel.audit_inputs(proof, *args)
    start = proof.index("\nTarget_3a_inputs :")
    end = proof.index("\n\n", start + 1)
    inputs = proof[start:end]
    zero, one = "(.Zero, ())", "(.Succ, ((.Zero, ()), ()))"
    for label, old, new in [
        ("header offset", f"(.Wasm_3a_Cell, ({zero}", f"(.Wasm_3a_Cell, ({one}"),
        ("record address", "(.Wasm_3a_Record, (x2", "(.Wasm_3a_Record, (x3"),
        ("data address", "(.Wasm_3a_Packed, (x3", "(.Wasm_3a_Packed, (x2"),
        ("length", "((Semantics_3a_count x0)", "((.Zero, ())"),
        ("set argument", "(.Wasm_3a_Long, (x1", "(.Wasm_3a_Long, (x2"),
    ]:
        assert inputs.count(old) == 1, label
        stale = proof[:start] + inputs.replace(old, new) + proof[end:]
        rejected(lambda: kernel.audit_inputs(stale, *args), f"wrong {label}")
    print("Rejected 5 wrong initial states")


def source(folder):
    ir, root, _ = checked_rows(folder)
    nodes, types = ir["nodes"], ir["types"]
    index, = (n for n in nodes.values() if n["kind"] == 22)
    view = nodes[index["left"]]
    name = nodes[view["left"]]
    count, = (n for n in nodes.values() if n["kind"] == 20)
    ref = types[name["type_id"]]
    reject_ir(ir, root, [
        (view, "integer", 49), (view, "type_id", 5), (name, "symbol", nodes[index["right"]]["symbol"]),
        (name, "type_id", 5), (index, "type_id", 5), (index, "left", name["id"]), (count, "first", name["id"]),
        (ref, "size", 8), (ref, "flags", 1), (types[ref["element"]], "size", 16), (types[ref["element"]], "kind", 6),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    evidence(folder, record)
    source(folder)
    reject_wasm(folder, record, CASES)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder / "Module.wasm",
                    str(record["wasm"]["function_index"])], check=True)
