"""Follow validation_thread_call_target from both table tests into diagnose."""
from changes import reached, tell_apart
from diagnostic_call import RESOLVER, altered
from diagnostic_failure import check_captures
import proof_machine as pm
from trusted import capture, kernel, syntax, wasm

MESSAGE = "thread_fn is spawned with thread_spawn, not called"


def controls(root, cap, sources):
    """Retain the symbol gates, distinct index operands and exact reporting text."""
    ir = {k: {row["id"]: dict(row) for row in cap.checked_rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = cap.checked_rows["pointer_bytes"]
    assert capture.capture_root(ir, root).modules() == cap.modules()
    nodes = ir["nodes"]
    first = nodes[nodes[nodes[root]["right"]]["first"]]
    leave = nodes[first["left"]]
    negative, clear = nodes[leave["left"]], nodes[leave["right"]]
    mask = nodes[clear["left"]]
    decl = nodes[first["next"]]
    target = nodes[decl["right"]]
    branch = nodes[nodes[decl["next"]]["first"]]
    test = nodes[branch["left"]]
    positive, enabled = nodes[test["left"]], nodes[test["right"]]
    bit = nodes[enabled["left"]]
    call = nodes[nodes[branch["right"]]["first"]]
    owner = nodes[call["first"]]
    token = nodes[owner["next"]]
    key = nodes[nodes[token["left"]]["right"]]
    message = ir["tokens"][nodes[token["next"]]["token"]]
    assert message["text"] == f'"{MESSAGE}"'
    tell_apart(ir, root, cap, [
        (leave, "integer", 52), (negative, "integer", 40), (clear, "integer", 38),
        (mask, "integer", 50), (nodes[mask["left"]], "symbol", target["symbol"]),
        (target, "symbol", nodes[mask["left"]]["symbol"]), (positive, "integer", 41),
        (test, "integer", 53), (enabled, "integer", 37), (bit, "integer", 50),
        (call, "symbol", -1), (owner, "symbol", key["symbol"]), (token, "symbol", -1),
        (key, "symbol", decl["symbol"]), (message, "text", '"different message"'),
    ])
    with altered(message, "text", '"different message"'):
        other = capture.capture_root(ir, root)
        try:
            syntax.check_syntax(other.evidence, other.checked_rows, sources)
        except ValueError as exc:
            assert str(exc).startswith("source check: token at ") and "differs from source" in str(exc), exc
        else:
            raise AssertionError("accepted stale thread message")


def origin(ir, root, diagnose):
    cap = capture.capture_root(ir, root)
    sources = syntax.collect(cap.checked_rows, ir["sources"])
    syntax.check_syntax(cap.evidence, cap.checked_rows, sources)
    assert (cap.report, cap.reporter) == (diagnose, "diagnose")
    assert cap.evidence["function"] == "validation_thread_call_target"
    nodes, symbols = cap.projected["observed"]
    for field, where, width, columns in (
        (nodes, ("nodes", 16, 4), 64, [("flags", 1, 8, 5), ("token", 3, 20, 4)]),
        (symbols, ("symbols", 48, 11), 112, [("node", 2, 16, 5), ("flags", 5, 40, 5)]),
    ):
        assert (field["name"], field["offset"], field["ordinal"]) == where
        table = field["table"]
        assert (table["mode"], table["stride"]) == ("dynamic", width)
        assert table["columns"] == [dict(name=n, ordinal=k, offset=o, type=t) for n, k, o, t in columns]
    controls(root, cap, sources)
    return cap


def quoted(module, i, diagnose, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 126, 126]), b"") and entry["local_groups"] == [[1, "i32"], [2, "i64"]]
    images = wasm.Static(set(), set(), views=set(), longest=len(MESSAGE))
    body = linked(reader, bodies, images=images)
    assert body.calls.count([diagnose, 3]) == 1
    assert body.code.count("W.DeadCall{") == body.code.count("W.DeadCall{" + wasm.groups(3071)) == 4
    assert images.views == {(74860, len(MESSAGE))}
    image = module.image(*next(iter(images.views)))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    outer, = pm.sequence(pm.parse(body.code))
    assert outer[0] == "W.Block"
    top = pm.sequence(outer[1][0])
    assert len(top) == 43 and top[0][0] == top[-2][0] == "W.Block"
    guard = pm.sequence(top[0][1][0])
    send = pm.sequence(top[-2][1][0])
    assert len(guard) == 7 and guard[3][0] == send[3][0] == "W.If32"
    assert send[-1][0] == "W.Call"
    parts = {"guard": guard, "target": top[1:-2], "check": send[:6],
             "args": send[6:-1], "return": top[-1:]}
    extra = f"""
{body.declaration(i)}

def thread_code() -> W.Code:
  callee{i}()

def thread_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, steps in parts.items():
        code = pm.body(steps, "W.End{}").replace("Target.", "")
        extra += f"\ndef thread_{part}() -> W.Code:\n  {code}\n"
    return extra, dict(entry, image=image)


EXITS = ("negative", "missing__symbol", "ordinary", "unresolved", "missing__definition", "unmarked", "missing__call")


def audit(proof, book, raw, cap, entry):
    check_captures(proof, [cap], "ThreadSource_3a_")
    caller = entry["thread"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", entry["function_index"])}
    prefix = "DiagnosticThread_3a_"
    links = "DiagnosticThreadLink_3a_"
    target = "Target_3a_thread__"
    assert {f"Target_3a_callee{i}", "Target_3a_diagnose", "CallerTarget_3a_code",
            target + "return"} <= reached(proof, [prefix + "split"])
    field = target + "text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [links + law])
        assert {links + "connected", "DiagnosticCall_3a_passed", "Record_3a_recorded", "Wasm_3a_exec",
                "ThreadSource_3a_tree", "ThreadSource_3a_inputs", field} <= used
        assert {prefix + part for part in ("guarded", "found", "verified", "sent", "projected",
                                           "source", "delivered", "supplied", "continues")} <= used
    for name in EXITS:
        used = reached(proof, ["DiagnosticThreadExit_3a_" + name])
        assert {"DiagnosticThreadExit_3a_full", prefix + "split", prefix + "projected", prefix + "guarded",
                "ThreadSource_3a_tree", "ThreadSource_3a_inputs", "Wasm_3a_exec", target + "return"} <= used
        if name in ("unresolved", "missing__definition", "unmarked", "missing__call"):
            assert {prefix + "found", prefix + "verified", "DiagnosticThreadExit_3a_leave"} <= used
        if name == "missing__call":
            assert prefix + "sent" in used
    start = caller["instruction_offset"]
    for at, old, new in ((5, 2, 1), (8, 0x53, 0x54), (12, 1, 0), (23, 48, 16), (75, 0x5a, 0x58),
                         (104, 40, 16), (120, 1, 2), (124, 0x51, 0x52), (128, 0, 1), (130, 1, 0),
                         (193, 0x5a, 0x58), (222, 16, 40), (245, 0x59, 0x55), (257, 16, 48), (309, 0x5a, 0x58),
                         (337, 8, 16), (355, 4, 2), (359, 0x52, 0x51), (362, 0, 1), (366, 0, 1),
                         (424, 1, 2), (430, 0x5a, 0x58), (445, 1, 2), (458, 20, 16), (473, 0xac, 0xad),
                         (475, 0xec, 0xed), (480, 6, 5), (482, 0x86, 0x88), (486, 0, 1)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited validation_thread_call_target at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    changes = [("projected", "ThreadSource_3a_tree", ".Semantics_3a_SignedGe", ".Semantics_3a_SignedGt")]
    for law, part, op, old, new in (
            ("guarded", "guard", "Small32", 40, 16),
            ("guarded", "guard", "Const64", 1, 2),
            ("guarded", "guard", "BrIf", 0, 1),
            ("found", "target", "Small32", 16, 40),
            ("verified", "check", "Power64", 16, 15),
            ("sent", "args", "Small32", 20, 16),
            ("sent", "args", "StaticView", 108, 107)):
        changes.append((law, "Target_3a_thread__" + part, number(op, old), number(op, new)))
    changes.extend([
        ("guarded", "Target_3a_thread__guard", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
        ("verified", "Target_3a_thread__check", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
        ("sent", "Target_3a_thread__args", ".Wasm_3a_ExtendS32", ".Wasm_3a_Extend32"),
    ])
    # Keep both short circuits and all four unsigned bounds checks.
    for law, part in (("guarded", "guard"), ("found", "target"), ("verified", "check"), ("sent", "args")):
        changes.append((law, "Target_3a_thread__" + part, ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"))
    changes.extend([
        ("projected", "ThreadSource_3a_tree", ".Semantics_3a_Or", ".Semantics_3a_And"),
        ("projected", "ThreadSource_3a_tree", ".Semantics_3a_And", ".Semantics_3a_Or"),
        ("guarded", "Target_3a_thread__guard", ".Wasm_3a_True32", ".Wasm_3a_False32"),
        ("guarded", "Target_3a_thread__guard", number("Br", 1), number("Br", 0)),
        ("verified", "Target_3a_thread__check", ".Wasm_3a_False32", ".Wasm_3a_True32"),
        ("verified", "Target_3a_thread__check", number("BrIf", 0), number("BrIf", 1)),
    ])
    prefix = "DiagnosticThread_3a_"
    baseline(*(prefix + law for law in sorted({law for law, *_ in changes})))
    for law, piece, old, new in changes:
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)

    # The unsigned bounds check and the address calculation each
    # read the call node. Replacing either use with the symbol fails.
    piece = "Target_3a_thread__args"
    key, wrong = number("Get", 1), number("Get", 2)
    before, between, after = proof[piece].split(key)
    reject(prefix + "sent", piece, before + wrong + between + key + after, "symbol bound")
    reject(prefix + "sent", piece, before + key + between + wrong + after, "symbol token")

    # Exercise complete caller executions, including the final branch
    # after leaving the inner block without invoking diagnose.
    exits = "DiagnosticThreadExit_3a_"
    goal = exits + "leave"
    baseline(goal, *(exits + name for name in EXITS))
    piece = "Target_3a_thread__return"
    branch = number("Br", 0)
    assert proof[piece].count(branch) == 1
    reject(goal, piece, proof[piece].replace(branch, number("Br", 1)), "wrong return depth")
