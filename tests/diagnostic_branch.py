"""Follow cg_branch from its serial miss into cg_fail."""
from changes import reached, tell_apart
from diagnostic_call import RESOLVER, altered
import proof_machine as pm
import record_diagnostic as record
from trusted import capture, kernel, syntax, wasm

MESSAGE = "wasm: branch target is outside this function"


def origin(ir, root, body):
    """The ordinary projection follows cg_body_fail and stops at cg_fail."""
    cap = capture.capture_root(ir, root)
    sources = syntax.collect(cap.checked_rows, ir["sources"])
    syntax.check_syntax(cap.evidence, cap.checked_rows, sources)
    assert cap.evidence["function"] == "cg_branch" and cap.report is None
    assert cap.evidence["stops"] == ["cg_fail"]
    assert cap.evidence["functions"][6]["root"] == body
    kernel.audit_stops(cap.evidence, cap.modules()["Capture.bend"], True)
    record, = cap.projected["others"]
    assert record["name"] == "CgBody&" and record["bytes"] == 361
    _, _, _, labels, par, failed, function = record["observed"]
    assert [(f["name"], f["ordinal"], f["offset"]) for f in (labels, par, failed, function)] == [
        ("labels", 6, 21), ("parallel", 21, 97), ("failed", 22, 98), ("function", 23, 99)]
    assert labels["table"] == dict(mode="dynamic", row=5, stride=8, fields=[],
                                   columns=[dict(ordinal=0, type=5, offset=0, name="value")])
    assert [f["type"] for f in (par, failed, function)] == [1, 1, 5]
    controls(root, cap, sources)
    return cap


def controls(root, cap, sources):
    ir = {k: {row["id"]: dict(row) for row in cap.checked_rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = cap.checked_rows["pointer_bytes"]
    assert capture.capture_root(ir, root).modules() == cap.modules()
    n = ir["nodes"]
    init = n[n[n[root]["right"]]["first"]]
    loop = n[init["next"]]
    test = n[loop["left"]]
    decrement = n[n[loop["right"]]["first"]]
    guard = n[decrement["next"]]
    equal = n[guard["left"]]
    index = n[equal["left"]]
    label = n[equal["right"]]
    opcode = n[n[guard["right"]]["first"]]
    when = n[opcode["next"]]
    done = n[n[n[n[when["next"]]["next"]]["next"]]["next"]]
    call = n[loop["next"]]
    owner = n[call["first"]]
    body = n[owner["next"]]
    function = n[body["next"]]
    message = ir["tokens"][n[function["next"]]["token"]]
    assert message["text"] == f'"{MESSAGE}"'
    tell_apart(ir, root, cap, [
        (test, "integer", 41), (n[test["right"]], "integer", 1),
        (decrement, "integer", 34), (equal, "integer", 38),
        (n[index["right"]], "symbol", label["symbol"]), (label, "symbol", init["symbol"]),
        (n[opcode["right"]], "integer", 13), (when, "left", guard["left"]),
        (done, "first", guard["left"]), (call, "symbol", -1),
        (owner, "symbol", body["symbol"]), (body, "symbol", owner["symbol"]),
        (function, "symbol", -1), (message, "text", '"changed branch diagnostic"'),
    ])
    with altered(message, "text", '"changed branch diagnostic"'):
        other = capture.capture_root(ir, root)
        try:
            syntax.check_syntax(other.evidence, other.checked_rows, sources)
        except ValueError as exc:
            assert str(exc).startswith("source check: token at ") and "differs from source" in str(exc), exc
        else:
            raise AssertionError("accepted stale cg_branch message")


def sections(code, i, image):
    outer = pm.sequence(pm.parse(code))
    assert len(outer) == 29 and outer[26][0] == "W.Block"
    top = pm.sequence(outer[26][1][0])
    assert len(top) == 44 and top[23][0] == top[43][0] == "W.Block"
    scan, = pm.sequence(top[23][1][0])
    assert scan[0] == "W.Loop"
    steps = pm.sequence(scan[1][0])
    assert len(steps) == 10 and steps[8][0] == "W.Block"
    test = pm.sequence(steps[8][1][0])
    assert len(test) == 87 and pm.show(test[36][1][0]) == "W.BrIf{0n}"
    error = pm.sequence(top[43][1][0])
    assert len(error) == 5 and error[0][0] == "W.Block" and error[4][0] == "W.Call"
    choose = pm.sequence(error[0][1][0])
    assert len(choose) == 30
    parts = {"frame": outer[:26], "close": outer[27:], "init": top[:23],
             "test": steps[:4], "tail": steps[4:], "turn": steps,
             "decrement": steps[4:8], "fetch": test[:33], "compare": test[33:37],
             "hit": test[37:], "failure": top[24:43], "parallel": choose, "send": error[1:4]}
    extra = f"""
def branch_code() -> W.Code:
  callee{i}()

def branch_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef branch_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, cg, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 127]), b"") and entry["local_groups"] == [[14, "i32"], [5, "i64"]]
    images = wasm.Static(set(), set(), views=set())
    body = linked(reader, bodies, images=images)
    assert body.calls.count([cg, 3]) == 1
    assert body.code.count(f"callee{record.FORWARD}()") == 4
    assert images.views == {(82130, len(MESSAGE))}
    image = module.image(*next(iter(images.views)))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    return body.declaration(i) + sections(body.code, i, image), dict(entry, image=image)


def audit(proof, book, raw, cap, entry):
    # Rename the captured source module, including calls between
    # bodies. The formatter already owns the Capture module.
    prefix = "BranchSource_3a_"
    terms = {k: v for k, v in proof.items() if k.startswith(prefix)}
    assert terms.keys() == {prefix + k for k in ("body1", "body2", "body3", "body4", "body5", "body6", "tree", "inputs")}
    quoted = "\n" + "\n\n".join(terms.values()).replace(prefix, "Capture_3a_") + "\n"
    signature = {name: getattr(cap, name)
                 for name in ("parameters", "results", "memory", "reference", "globals", "writer", "projected",
                              "report", "emission")}
    signature["written"] = cap.record_positions[cap.written]
    kernel.audit_tree(quoted, cap.modules()["Capture.bend"], cap.evidence["functions"])
    kernel.audit_inputs(quoted, signature, cap.evidence, "cg_branch", None)
    for law in ("stopped", "silent"):
        assert terms.keys() <= reached(proof, ["DiagnosticBranchSource_3a_" + law])

    caller, target = entry["branch"], entry["callers"][0]["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    # Four record-forwarding calls belong to the unentered label-hit arm.
    assert functions[i][1] == {("callee", RESOLVER), ("callee", record.FORWARD), ("callee", target)}
    field = "Target_3a_branch__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticBranch_3a_"
    for law in ("split", "quoted"):
        used = reached(proof, [prefix + law])
        assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_branch__close"} <= used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticBranchLink_3a_" + law])
        assert {"DiagnosticBranchLink_3a_linked", "DiagnosticFailure_3a_passed",
                "DiagnosticCall_3a_passed", "Record_3a_recorded", "Wasm_3a_exec", field} <= used
        assert {prefix + k for k in ("frame", "initialized", "empty", "copied", "serial", "sent", "delivered")} <= used
        assert {"DiagnosticBranchWalk_3a_" + k for k in (
            "delivered", "walk", "tested", "step", "fetched", "compared", "copied", "forwarded")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 24, 16), (90, 3, 2), (98, 1, 0), (106, 21, 17), (130, 20, 16),
                         (151, 0x88, 0x87), (162, 0x57, 0x55), (164, 1, 0), (169, 0x7d, 0x7c),
                         (235, 0x5a, 0x58), (265, 2, 1), (266, 0x51, 0x52), (269, 0, 1),
                         (271, 12, 13), (282, 13, 12), (1833, 0, 1), (1837, 0, 1),
                         (1845, 1, 0), (1853, 0xe3, 0xe2), (1872, 0xd2, 0xd3),
                         (1897, 0xe1, 0xe2), (1915, 0, 1), (1925, 0xe2, 0xe1),
                         (1959, 5, 6), (1961, 18, 19), (1963, 19, 18), (1965, 0xcf, 0xd0), (1970, 4, 5)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited cg_branch at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    changes = []
    for law, part, op, old, new in (
            ("frame", "frame", "Small32", 24, 16),
            ("initialized", "init", "Small32", 21, 17),
            ("empty", "test", "BrIf", 1, 0),
            ("copied", "failure", "Small32", 99, 98),
            ("copied", "failure", "StaticView", 82, 83),
            ("serial", "parallel", "Small32", 97, 98),
            ("sent", "send", "Get", 5, 6),
            ("sent", "send", "Get", 18, 19),
            ("sent", "send", "Get", 19, 18)):
        changes.append((law, "Target_3a_branch__" + part, number(op, old), number(op, new)))
    changes.append(("empty", "Target_3a_branch__test", ".Wasm_3a_LeS64", ".Wasm_3a_LtS64"))
    prefix = "DiagnosticBranch_3a_"
    baseline(*(prefix + law for law in sorted({law for law, *_ in changes})))
    for law, piece, old, new in changes:
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
    source = "DiagnosticBranchSource_3a_"
    baseline(source + "silent", source + "stopped")
    op = "BranchSource_3a_body6"
    assert proof[op].count("(.True, ())") == 1
    reject(source + "silent", op, proof[op].replace("(.True, ())", "(.False, ())"), "cleared instead of set")

    scan = "DiagnosticBranchWalk_3a_"
    edits = [
        ("step", "decrement", ".Wasm_3a_Sub64", ".Wasm_3a_Add64"),
        ("fetched", "fetch", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
        ("fetched", "fetch", number("Small32", 21), number("Small32", 17)),
        ("fetched", "fetch", number("Small32", 3), number("Small32", 2)),
        ("compared", "compare", number("Get", 2), number("Get", 18)),
        ("compared", "compare", ".Wasm_3a_Eq64", ".Wasm_3a_Ne64"),
        ("compared", "compare", number("BrIf", 0), number("BrIf", 1)),
        ("copied", "failure", number("Small32", 99), number("Small32", 98)),
    ]
    baseline(*(scan + law for law in sorted({law for law, *_ in edits})))
    for law, part, old, new in edits:
        piece = "Target_3a_branch__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(scan + law, piece, proof[piece].replace(old, new), law)
