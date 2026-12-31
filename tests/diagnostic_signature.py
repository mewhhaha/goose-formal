"""The void-type diagnostic at the start of coroutine signature validation."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "coroutine signature type cannot be void"


def source(printer, root, reporter):
    n, edits = printer.nodes, []
    shape = Operands(printer, "coroutine signature", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and fn["left"] == -1 and printer.text(fn) == "coro_validate_header_type"
           and printer.symbols[fn["symbol"]]["node"] == root, "changed coroutine signature declaration")
    p, fn_tok, ty, what, param = shape.params(fn, ["&Program", "i64", "i64", "[]u8#1", "i64"])
    expect([printer.text(x) for x in (p, fn_tok, ty, what, param)] ==
           ["p", "fn_tok", "ty", "what", "param_tok"], "changed signature parameters")
    default = n[param["right"]]
    shape.op(default, 18, 22, -1)
    shape.op(n[default["left"]], 12, 1, -1)
    first, token, test = shape.statements(n[fn["right"]])[:3]
    below, early = shape.branch(first)
    index, zero = shape.pair(below, 39)
    shape.ref(index, ty)
    shape.op(zero, 12, 0, 5)

    choose = n[token["right"]]
    expect(token["kind"] == 10 and token["type_id"] == 5 and printer.symbols[token["symbol"]]["owner"] == root
           and choose["kind"] == 27 and choose["type_id"] == 5 and choose["third"] >= 0,
           "expected signature token selection")
    used, start = shape.pair(n[choose["left"]], 42)
    shape.ref(used, param)
    shape.op(start, 12, 0, 5)
    yes, = shape.statements(n[choose["right"]])
    no, = shape.statements(n[choose["third"]])
    shape.ref(yes, param)
    shape.ref(no, fn_tok)
    edits.extend([(token, "kind", 4), (choose, "kind", 28), (choose, "third", choose["right"]),
                  (choose, "right", choose["third"]), (choose, "type_id", 4)])

    expect(test["kind"] == 27 and test["third"] == -1, "wrong signature guard")
    kind, void = shape.pair(n[test["left"]], 37)
    shape.type_field(kind, p, ty, 0, "kind", 0)
    shape.constant(void, "TY_VOID", 1)
    edits.extend([(test, "kind", 28), (test, "third", test["right"])])

    actions = shape.statements(n[test["right"]])
    expect(len(actions) == 2, "expected a report followed by a return")
    call, stop = actions
    callee, (owner, position, message) = shape.call(call, "diagnose", 0)
    expect(callee["id"] == reporter, "wrong signature reporter")
    shape.ref(owner, p)
    shape.ref(position, token)
    expect(message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"'
           and message["type_id"] == 12 and message["integer"] == 0, "wrong signature message")
    for exit_node in (early, stop):
        expect(exit_node["kind"] == 33 and exit_node["first"] == -1 and exit_node["symbol"] == fn["symbol"],
               "wrong signature return")
        edits.extend([(exit_node, "symbol", -1), (exit_node, "first", index["id"])])
    edits.extend([(call, "next", -1), (call, "type_id", 1), (message, "kind", 12),
                  (message, "token", index["token"]), (message, "integer", 1),
                  (zero, "type_id", 4), (start, "type_id", 4), (index, "type_id", 4)])
    return edits


def origin(printer, root, reporter):
    for row, key, wrong in source(printer, root, reporter):
        with altered(row, key, wrong):
            try:
                source(printer, root, reporter)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited coroutine signature at {row['id']}.{key}")


def sections(code, i, image):
    outer = pm.sequence(pm.parse(code))
    assert len(outer) == 41 and outer[36][0] == "W.Block"
    top = pm.sequence(outer[36][1][0])
    assert len(top) == 28 and all(top[k][0] == "W.Block" for k in (2, 3, 4))
    signed, position, check = [pm.sequence(top[k][1][0]) for k in (2, 3, 4)]
    assert len(signed) == 5 and len(position) == 3 and position[0][0] == "W.Block"
    first = pm.sequence(position[0][1][0])
    assert len(first) == 7 and len(check) == 46 and check[44][0] == "W.Call"
    parts = {"frame": outer[:36], "close": outer[37:], "channel": top[:2],
             "sign": signed[:3], "skip": signed[3:], "select": first[:3], "take": first[3:],
             "default": position[1:], "kind": check[:39], "jump": check[39:41],
             "send": check[41:44], "exit": check[45:]}
    extra = f"""
def signature_code() -> W.Code:
  callee{i}()

def signature_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef signature_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, diagnose, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 126, 126, 126, 126]), b"") and entry["local_groups"] == [[13, "i64"], [15, "i32"]]
    # Retain all five diagnostic sites when checking the split before the first call.
    images = wasm.Static(set(), set(), views=set(), longest=160)
    body = linked(reader, {j: bodies[j] for j in (RESOLVER, diagnose)}, images=images)
    assert body.calls.count([diagnose, 3]) == 5 and body.code.count(f"callee{diagnose}()") == 5
    assert (67270, len(MESSAGE)) in images.views
    image = module.image(67270, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    return body.declaration(i) + sections(body.code, i, image), dict(entry, image=image)


def audit(proof, book, raw, entry):
    caller, target = entry["signature"], entry["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", target)}
    field = "Target_3a_signature__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticSignature_3a_"
    used = reached(proof, [prefix + "split"])
    assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_signature__close",
            "Target_3a_signature__exit", prefix + "other", prefix + "invoke"} <= used
    used = reached(proof, [prefix + "negative"])
    assert {prefix + k for k in ("split", "early", "signed", "restored", "budget", "outer")} <= used
    used = reached(proof, [prefix + "trapped"])
    assert {prefix + k for k in ("split", "denied", "proceed", "inspected", "positioned", "budget")} <= used
    assert "DiagnosticThreadExit_3a_short" in used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticSignatureLink_3a_" + law])
        assert {"DiagnosticSignatureLink_3a_connected", "DiagnosticCall_3a_passed",
                "DiagnosticThread_3a_safe", "Record_3a_recorded", field, "Target_3a_signature__send"} <= used
        assert {prefix + k for k in ("chosen", "wanted", "proceed", "signed", "positioned", "selected",
                                     "inspected", "outer", "sequence")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 224, 208), (80, 3, 0), (82, 19, 20), (104, 200, 196),
                         (112, 3, 0), (114, 24, 25), (118, 2, 1), (120, 0, 1),
                         (121, 89, 87), (123, 0, 1), (125, 1, 0), (132, 4, 1),
                         (134, 0, 1), (135, 83, 87), (137, 0, 1), (139, 4, 1),
                         (141, 5, 6), (143, 1, 0), (146, 1, 4), (148, 5, 6),
                         (153, 0, 18), (155, 246, 245), (161, 20, 16), (164, 4, 8),
                         (175, 0, 4), (177, 24, 16), (182, 25, 26), (185, 20, 16),
                         (190, 25, 24), (193, 0, 8), (206, 15, 16), (208, 2, 4),
                         (210, 15, 16), (212, 32, 31), (214, 90, 88), (227, 15, 16),
                         (230, 2, 1), (233, 180, 188), (235, 108, 106), (238, 180, 188),
                         (244, 8, 4), (249, 8, 4), (255, 0, 8), (257, 1, 2),
                         (258, 81, 82), (261, 0, 1), (263, 0, 18), (265, 5, 4),
                         (267, 198, 199), (268, 141, 140), (271, 240, 224), (274, 134, 136),
                         (277, 1, 0), (2486, 134, 136), (13127, 134, 136), (13146, 19, 24),
                         (13150, 18, 19)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited coro_validate_header_type at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticSignature_3a_"
    edits = []
    for step, part, op, old, new in (
            ("outer", "frame", "Small32", 96, 80),
            ("outer", "frame", "Small32", 72, 68),
            ("outer", "frame", "Tee", 18, 17),
            ("outer", "frame", "Set", 19, 20),
            ("outer", "channel", "Set", 24, 23),
            ("restored", "close", "Get", 19, 18),
            ("restored", "close", "Get", 18, 19),
            ("signed", "sign", "Get", 2, 1),
            ("signed", "sign", "Const64", 0, 1),
            ("signed", "skip", "BrIf", 0, 1),
            ("signed", "skip", "Br", 1, 0),
            ("positioned", "select", "Get", 4, 1),
            ("positioned", "select", "Const64", 0, 1),
            ("positioned", "take", "BrIf", 0, 1),
            ("positioned", "take", "Br", 1, 0),
            ("positioned", "take", "Get", 4, 1),
            ("positioned", "take", "Set", 5, 6),
            ("positioned", "default", "Get", 1, 4),
            ("positioned", "default", "Set", 5, 6),
            ("inspected", "kind", "Get", 0, 18),
            ("inspected", "kind", "Small32", 20, 16),
            ("inspected", "kind", "Load32", 20, 16),
            ("inspected", "kind", "Load32", 0, 4),
            ("inspected", "kind", "Tee", 25, 24),
            ("inspected", "kind", "Set", 15, 16),
            ("inspected", "kind", "Const64", 1, 2),
            ("inspected", "jump", "BrIf", 0, 1),
            ("inspected", "send", "Get", 0, 18),
            ("inspected", "send", "Get", 5, 4),
            ("inspected", "send", "StaticView", 70, 71)):
        edits.append((step, part, number(op, old), number(op, new)))
    edits.extend([("signed", "sign", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
                  ("positioned", "select", ".Wasm_3a_LtS64", ".Wasm_3a_GtS64"),
                  ("inspected", "kind", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                  ("inspected", "kind", ".Wasm_3a_Mul32", ".Wasm_3a_Add32"),
                  ("inspected", "kind", ".Wasm_3a_Eq64", ".Wasm_3a_Ne64")])
    baseline(prefix + "chosen", prefix + "early")
    for step, part, old, new in edits:
        piece = "Target_3a_signature__" + part
        assert proof[piece].count(old) == 1, (step, piece)
        reject(prefix + step, piece, proof[piece].replace(old, new), part)
