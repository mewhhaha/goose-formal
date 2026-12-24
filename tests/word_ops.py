"""Recheck low-level word operations against altered checked inputs and actual compiler bytes."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture
from trusted.contracts import return_value
from trusted.layout import checked_signature

# Two identical S_CAPTURE tests. The bounds check identifies the first.
CAPTURE_LOAD = "b6c000108418000b2009a7200aa741f0006c6a41f00010fd1741286a410810fd17410810fd17290300"

CLASS_LINKS = [
    ("use the frame as the class root", "413f10fd1741386a", "413f10fd1741346a"),
    ("read a neighboring frame field", "41e6026a410810fd", "41ee026a410810fd"),
    ("zero extend the class index", "00ac200141b827", "00ad200141b827"),
    ("include the class boundary", "29030053450d00", "29030057450d00"),
]

# The checker compares an i32 with a negated literal at width i32.
# Swapping in a zero extension and an i64 comparison keeps the length.
# The interpreter has no rule for that mixed comparison, so the proof stops.
SENTINELS = {
    "is_sentinel": [
        ("change the constant", "427da746", "427ca746"),
        ("zero extend the operand", "427da746", "ad427d51"),
        ("check inequality", "427da746", "427da747"),
    ],
    "is_set": [
        ("change the constant", "427fa747", "427ea747"),
        ("zero extend the operand", "427fa747", "ad427f52"),
        ("check equality", "427fa747", "427fa746"),
    ],
    "is_lowest": [
        ("change the constant", "428080808078a746", "42808080807ca746"),
        ("zero extend the operand", "428080808078a746", "ad42808080807851"),
        ("check inequality", "428080808078a746", "428080808078a747"),
    ],
}
RETURNS = {
    "or_unset": [("return -2", "427fa7", "427ea7"), ("test another value", "4107", "4106")],
}

CASES = {
    **RETURNS,
    **SENTINELS,
    "same_flag": [("check inequality", "200546", "200547")],
    "different_flag": [("check equality", "200547", "200546")],
    "life_root_class": [
        ("invert slotread", "41196a410110fd17410110fd172d000047", "41196a410110fd17410110fd172d000046"),
        ("invert temporary test", "41ff0171470d002000", "41ff0171460d002000"),
        ("different capture bit", CAPTURE_LOAD + "42800183", CAPTURE_LOAD + "42800283"),
    ],
    "life_alt_same": [
        ("invert exact", "41186a410110fd17410110fd172d000046", "41186a410110fd17410110fd172d000047"),
        ("read the previous flag", "411a6a410110fd17410110fd172d000046", "41196a410110fd17410110fd172d000046"),
        ("compare next instead of component", "41146a410410fd17410410fd1728020046", "41106a410410fd17410410fd1728020046"),
    ],
    "life_kill_matches_root": [
        *CLASS_LINKS,
        ("drop frame zero", "41004e0d00200641", "41004a0d00200641"),
    ],
    "life_root_is_slot_container": [
        *CLASS_LINKS,
        ("read the function flag as global", "00420283420052", "00420183420052"),
    ],
    "cg_terminal": [
        ("return falls through", "ac4221510b", "ac4224510b"),
        ("read the right child on an expression", "41246a410410fd", "41286a410410fd"),
        ("read the left child on an assignment", "41286a410410fd", "41246a410410fd"),
        ("zero extend the left child", "ac210a230b2108", "ad210a230b2108"),
    ],
    "cg_borrowed_sequence": [
        ("drop a name", "ac4211510b", "ac4212510b"),
        ("accept the adjacent field tag", "ac4206510541", "ac4207510541"),
        ("pass the type as unsigned", "00ac2109230b", "00ad2109230b"),
        ("change the unary operation", "004233510b", "004232510b"),
    ],
    "cg_fresh_aggregate_expr": [
        ("accept a different record tag", "ac421a520d00", "ac421b520d00"),
        ("zero extend the type", "00ac2002510d00", "00ad2002510d00"),
        ("accept non-function indirect calls", "200a420a51047f", "200a420951047f"),
        ("select the wrong symbol bit", "00420183420052", "00420283420052"),
    ],
    "cg_call_sroa_return": [
        ("drop the builtin exclusion", "42c10083420151", "42c00083420151"),
        ("read the node instead of the flags", "41286a410810fd", "41106a410810fd"),
        ("zero extend the symbol", "00ac2106230b", "00ad2106230b"),
        ("zero extend the returned slot", "00ac21030c000b", "00ad21030c000b"),
    ],
    "cg_temp_node_pins": [
        ("test the wrong function flag", "00420183420052", "00420283420052"),
        ("pass the symbol as unsigned", "00ac2109230b", "00ad2109230b"),
        ("read the adjacent pin", "2d0000410047", "2d0001410047"),
        ("invert the byte test", "2d0000410047", "2d0000410046"),
    ],
    "life_value_roots": [
        ("drop the zero type", "41004e047f", "41004a047f"),
        ("unsigned helper argument", "280200ac2103230b", "280200ad2103230b"),
        ("ignore the length sign", "2903004200590541", "29030042005a0541"),
        ("read contents on a reference", "2001412510fd1741086a", "2001412510fd17410c6a"),
        ("zero extend the contents", "ac21020c000b", "ad21020c000b"),
    ],
    "opt_key_unsigned_raw": [
        ("reject symbol zero", "20014200590d00", "20014200550d00"),
        ("use symbol zero for field zero", "20024200590d00", "20024200550d00"),
        ("include a field past the end", "42208853450d00", "42208857450d00"),
        ("pass unsigned field type", "00ac10eb0d", "00ad10eb0d"),
    ],
    "cc_function_result": [
        ("pass an unsigned ID to cc_kind", "2007ac2104", "2007ad2104"),
        ("index elements with an unsigned ID", "2007ac2204", "2007ad2204"),
        ("accept the adjacent tag", "420a52450d00", "420b52450d00"),
        ("return count instead of element", "41086a410810fd17410810fd172903002102",
         "41106a410810fd17410810fd172903002102"),
    ],
    "wchk_op_bucket_key": [
        ("return words in reverse order", "200420050b", "200520040b"),
        ("change first kind multiplier", "42b1f3ddf1097e", "42b2f3ddf1097e"),
        ("use a different high part", "2006421d8885", "2006421c8885"),
        ("read count for left declaration", "41186a410810fd17410810fd172903002107",
         "41106a410810fd17410810fd172903002107"),
        ("use left kind for right kind", "200842f794afaf08", "200642f794afaf08"),
    ],
    "add_u32": [("subtract", "200020016a", "200020016b")],
    "add_u64": [("subtract", "200020017c", "200020017d")],
    "add_byte64": [("drop the low byte bit", "41ff0171", "41fe0171")],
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
        ("clear by OR", "86427f8583", "86427f8584"),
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
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    if name in ("cc_function_result", "opt_key_unsigned_raw", "life_value_roots", "cg_borrowed_sequence",
                "cg_fresh_aggregate_expr", "cg_call_sroa_return", "cg_temp_node_pins", "cg_terminal",
                "life_root_is_slot_container", "life_kill_matches_root"):
        target = nodes[captured.evidence["functions"][1]["root"]]
        calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == target["symbol"]
                 and nodes[nodes[n["first"]]["next"]]["type_id"] == 4]
        assert len(calls) == {"cg_terminal": 2, "life_root_is_slot_container": 3,
                              "life_kill_matches_root": 3}.get(name, 1)
        param = nodes[nodes[target["first"]]["next"]]
        assert param["type_id"] == 5
        mutations = [(param, "type_id", 3), (param, "type_id", 9)]
        for call in calls:
            arg = nodes[nodes[call["first"]]["next"]]
            mutations.extend([(arg, "type_id", 8), (arg, "type_id", 5), (arg, "coerced_type", 9),
                              (call, "type_id", 4)])
        reject_ir(ir, root, mutations)
        if name == "cg_temp_node_pins":
            pins = ["field", "m", "fn_pin_ret"]
            for source, index in ((["field", "p", "nodes"], 0), (pins, True), (pins, pins)):
                try:
                    return_value(["==", ["byte", source, index], 0], captured.evidence)
                except ValueError as exc:
                    assert "byte" in str(exc)
                else:
                    raise AssertionError("accepted wrong byte lookup domains")
    elif name == "wchk_op_bucket_key":
        assert record["signature"]["results"] == [9, 9] and record.get("contracts") is None
        signature = captured.evidence["functions"][0]
        params = b"\x7f\x7e\x7e\x7e"
        checked_signature(signature, (params, b"\x7e\x7e"))
        for result in (b"\x7e", b"\x7f\x7e", b"\x7e\x7f"):
            try:
                checked_signature(signature, (params, result))
            except ValueError as error:
                assert "differs from Goose ABI" in str(error)
            else:
                raise AssertionError("accepted wrong result types for the operator key")
        first = nodes[nodes[root]["left"]]
        second = nodes[first["next"]]
        sig = ir["types"][nodes[root]["type_id"]]
        pair = ir["types"][sig["element"]]
        ret, = [n for n in nodes.values() if n["kind"] == 33]
        left = nodes[ret["first"]]
        right = nodes[left["next"]]
        reject_ir(ir, root, [
            (first, "type_id", 5), (second, "type_id", 5), (first, "next", -1),
            (pair, "count", 1), (pair, "first", second["id"]),
            (left, "next", -1), (right, "type_id", 5),
        ])
    elif name in ("life_alt_same", "life_root_class", "same_flag", "different_flag"):
        bits = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] in (37, 38)
                and nodes[n["left"]]["type_id"] == 1]
        assert len(bits) == (3 if name.startswith("life_") else 1)
        changes = []
        for test in bits:
            changes.extend([(test, "aux", 1), (test, "integer", 75 - test["integer"]),
                            (nodes[test["left"]], "type_id", 4), (nodes[test["right"]], "type_id", 5),
                            (test, "type_id", 5)])
        reject_ir(ir, root, changes)
        if not name.startswith("life_"):
            for expr in (["==", "a", 1], ["!=", 0, "b"], ["<", "a", "b"]):
                try:
                    return_value(expr, captured.evidence)
                except ValueError:
                    pass
                else:
                    raise AssertionError(f"accepted invalid flag comparison {expr}")
    elif name in RETURNS:
        neg, = [n for n in nodes.values() if n["kind"] == 18]
        magnitude = nodes[neg["left"]]
        reject_ir(ir, root, [
            (neg, "type_id", 9), (neg, "integer", 48), (neg, "coerced_type", 4),
            (magnitude, "type_id", 4), (magnitude, "coerced_type", 4),
        ])
    elif name in SENTINELS:
        test, = [n for n in nodes.values() if n["kind"] == 19]
        left, neg = nodes[test["left"]], nodes[test["right"]]
        magnitude = nodes[neg["left"]]
        reject_ir(ir, root, [
            (test, "aux", 8), (test, "type_id", 5), (test, "integer", 75 - test["integer"]),
            (test, "symbol", nodes[root]["symbol"]), (left, "type_id", 8), (left, "coerced_type", 5),
            (neg, "type_id", 9), (neg, "integer", 48), (neg, "coerced_type", 4),
            (magnitude, "type_id", 4), (magnitude, "coerced_type", 4),
        ])
        # Keep the token consistent so each value reaches the literal check.
        token = ir["tokens"][magnitude["token"]]
        value, text = magnitude["integer"], token["text"]
        for wrong in (0, (1 << 31) + 1):
            magnitude["integer"], token["text"] = wrong, str(wrong)
            try:
                capture.capture_root(ir, root)
            except ValueError as exc:
                assert str(exc).startswith("IR capture: expected a negated i32 literal"), exc
            else:
                raise AssertionError(f"accepted literal -{wrong}")
        magnitude["integer"], token["text"] = 5, "5"
        changed = capture.capture_root(ir, root).modules()["Capture.bend"]
        assert changed != captured.modules()["Capture.bend"]
        magnitude["integer"], token["text"] = value, text
    elif name in ("add_u32", "add_u64", "add_byte64"):
        expr, = [n for n in nodes.values() if n["kind"] == 19]
        left, right = nodes[expr["left"]], nodes[expr["right"]]
        other = 9 if name == "add_u32" else 8
        reject_ir(ir, root, [
            (left, "type_id", other), (right, "type_id", other), (expr, "type_id", other),
            (expr, "aux", other), (expr, "integer", 22), (expr, "symbol", nodes[root]["symbol"]),
        ])
    elif name in ("shift_i64", "join_flags"):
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
            (neg, "coerced_type", 9), (neg, "symbol", nodes[root]["symbol"]),
            (ir["tokens"][neg["token"]], "text", "!"),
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
    if name == "life_root_class":
        reject_wasm(folder, record, CASES[name])
        reject_wasm(folder, record, [
            ("invert same type ID", "20012002520d00", "20012002510d00"),
        ], callee="life_same")
    elif name in ("same_flag", "different_flag", *SENTINELS):
        reject_wasm(folder, record, CASES[name], "execution")
    elif name == "check_constant_wrap":
        reject_wasm(folder, record, CASES[name][:2], "dispatch")
        reject_wasm(folder, record, CASES[name][2:], "computed")
    else:
        goal = "body" if name in ("cg_memo_write", "cg_memo_set", "wchk_op_bucket_key") else "Target.execution"
        # Elaborating the changed memo predicate overflows Bend's stack.
        # Check the original body theorem and all seven edits directly in BendTT.
        reject_wasm(folder, record, CASES[name], goal, isolated=name == "cg_memo_write")
