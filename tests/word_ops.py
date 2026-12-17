"""Recheck low-level word operations against altered checked inputs and actual compiler bytes."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm

CASES = {
    "shift_i64": [
        ("right shift", "200186", "200187"),
        ("use value as count", "2000200186", "2000200086"),
    ],
    "flip_u64": [
        ("clear high bit of complement mask", "427f85", "427e85"),
        ("OR instead of XOR", "427f85", "427f84"),
    ],
    "join_flags": [
        ("AND instead of OR", "7241ff0171", "7141ff0171"),
        ("clear lowest bit", "7241ff0171", "7241fe0171"),
        ("duplicate input", "2004200572", "2004200472"),
    ],
    "cg_memo_write": [
        ("freeze", "2d0000450d00", "2d0000450d01"),
        ("stale key", "42017c510d00", "42017c520d00"),
        ("reset key", "42017c421086", "42017c420f86"),
        ("predicate", "420220027e", "420320027e"),
        ("complement", "86427f8583", "86427e8583"),
        ("payload", "200320068684", "200320068884"),
    ],
    "cg_memo_set": [
        ("false", "42012108", "42002108"),
        ("true", "42032108", "42022108"),
        ("return flag", "200521040c00", "410021040c00"),
    ],
    "check_constant_wrap": [
        ("width", "421021030c01", "420f21030c01"),
        ("fallback", "42c000530d00", "42c000570d00"),
        ("unsigned type", "2006420651047f", "2006420551047f"),
        ("sign bit", "42017d8683420051", "42027d8683420051"),
        ("negative", "86834200510d00", "86834200520d00"),
        ("complement", "2004427f8584", "2004427e8584"),
    ],
    "life_assume_meta": [
        ("frame shift", "420686", "420586"),
        ("flag mask", "42042107", "42082107"),
        ("overlapping state", "200384a7", "200385a7"),
        ("query shifted right", "420386", "420387"),
    ],
}


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    if name in ("shift_i64", "join_flags"):
        expr, = [n for n in nodes.values() if n["kind"] == 19]
        left, right = nodes[expr["left"]], nodes[expr["right"]]
        reject_ir(ir, root, [
            (right, "type_id", 9), (left, "type_id", 9), (expr, "type_id", 9),
            (expr, "aux", 9), (expr, "third", left["id"]), (expr, "first", right["id"]),
            (expr, "symbol", nodes[root]["symbol"]), (expr, "right", -1),
        ])
    elif name == "flip_u64":
        neg, = [n for n in nodes.values() if n["kind"] == 18]
        reject_ir(ir, root, [
            (neg, "type_id", 5), (neg, "integer", 43),
            (nodes[neg["left"]], "type_id", 5), (neg, "right", neg["left"]),
        ])
    elif name in ("cg_memo_write", "cg_memo_set"):
        neg, = [n for n in nodes.values() if n["kind"] == 18 and n["integer"] == 48]
        mask = nodes[neg["left"]]
        count = nodes[mask["right"]]
        ret, = [n for n in nodes.values() if n["kind"] == 33 and n["first"] == -1]
        reject_ir(ir, root, [
            (neg, "integer", 43), (neg, "type_id", 9), (neg, "third", mask["id"]),
            (mask, "type_id", 9), (count, "type_id", 9), (count, "coerced_type", 4),
            (ret, "symbol", -1), (ret, "left", mask["id"]),
        ])
    elif name == "check_constant_wrap":
        neg, = [n for n in nodes.values() if n["kind"] == 18 and n["integer"] == 48]
        shifts = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 43]
        assert len(shifts) == 2
        reject_ir(ir, root, [
            (neg, "type_id", 9), (neg, "integer", 44), (neg, "symbol", nodes[root]["symbol"]),
            (nodes[neg["left"]], "type_id", 9), (shifts[0], "third", neg["id"]),
            (nodes[shifts[1]["right"]], "type_id", 9),
        ])
    elif name == "life_assume_meta":
        shifts = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 43]
        assert len(shifts) == 2
        shift = shifts[0]
        amount = nodes[shift["right"]]
        cast, = [n for n in nodes.values() if n["kind"] == 45]
        reject_ir(ir, root, [
            (shift, "integer", 44), (shift, "aux", 9),
            (amount, "type_id", 9), (amount, "integer", 64),
            (cast, "type_id", 8),
        ])
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if name == "check_constant_wrap":
        reject_wasm(folder, record, CASES[name][:2], "dispatch")
        reject_wasm(folder, record, CASES[name][2:], "computed")
    else:
        goal = "body" if name in ("cg_memo_write", "cg_memo_set") else "Target.execution"
        reject_wasm(folder, record, CASES[name], goal)
