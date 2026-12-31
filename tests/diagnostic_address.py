"""The first serial report for a missing assignment location in cg_address."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "wasm: missing assignment location"


def source(printer, root, reporter):
    n, edits = printer.nodes, []
    shape = Operands(printer, "assignment location", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and fn["left"] == -1 and printer.text(fn) == "cg_address"
           and printer.symbols[fn["symbol"]]["node"] == root, "changed assignment address declaration")
    p, _, f, node = shape.params(fn, ["&Program", "&CgModule", "&CgBody", "i64"])
    first = shape.statements(n[fn["right"]])[0]
    expect(first["kind"] == 27 and first["third"] == -1, "expected the initial missing node guard")
    edits.append((first, "third", first["right"]))
    arg, zero = shape.pair(n[first["left"]], 39)
    expect(printer.text(n[first["left"]]) == "<", "wrong assignment node comparison")
    shape.ref(arg, node)
    shape.op(zero, 12, 0, 5)
    expect(printer.text(zero) == "0", "changed assignment node bound")
    actions = shape.statements(n[first["right"]])
    expect(len(actions) == 2, "expected a report followed by a return")
    call, stop = actions
    callee, (owner, body, missing, message) = shape.call(call, "cg_body_fail", 0)
    expect(callee["id"] == reporter, "wrong assignment reporter")
    shape.ref(owner, p)
    shape.ref(body, f)
    shape.ref(missing, node)
    expect(message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"'
           and message["type_id"] == 12 and message["integer"] == 0, "wrong assignment message")
    expect(stop["kind"] == 33 and stop["first"] == -1 and stop["symbol"] == fn["symbol"],
           "wrong missing assignment return")
    edits.extend([(first, "kind", 28), (n[fn["right"]], "first", first["next"]),
                  (arg, "type_id", 4), (zero, "type_id", 4), (zero, "token", arg["token"]),
                  (call, "next", -1), (call, "type_id", 1), (message, "kind", 12),
                  (message, "token", arg["token"]), (message, "integer", 1),
                  (stop, "symbol", -1), (stop, "first", arg["id"])])
    return edits


def origin(printer, root, reporter):
    for row, key, wrong in source(printer, root, reporter):
        with altered(row, key, wrong):
            try:
                source(printer, root, reporter)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited assignment address at {row['id']}.{key}")


def sections(code, i, image):
    outer = pm.sequence(pm.parse(code))
    assert len(outer) == 41 and outer[38][0] == "W.Block"
    top = pm.sequence(outer[38][1][0])
    assert len(top) == 48 and top[0][0] == "W.Block"
    miss = pm.sequence(top[0][1][0])
    assert len(miss) == 16 and miss[14][0] == "W.Block"
    failure = pm.sequence(miss[14][1][0])
    assert len(failure) == 5 and failure[0][0] == "W.Block" and failure[4][0] == "W.Call"
    parallel = pm.sequence(failure[0][1][0])
    assert len(parallel) == 30
    parts = {"frame": outer[:38], "close": outer[39:], "sign": miss[:3], "jump": miss[3:4],
             "args": miss[4:14], "parallel": parallel, "send": failure[1:4], "exit": miss[15:]}
    extra = f"""
def address_code() -> W.Code:
  callee{i}()

def address_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef address_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, cg, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 127, 126]), b"") and entry["local_groups"] == [[20, "i64"], [25, "i32"]]
    # The unexecuted suffix contains two more calls to cg_fail and a
    # large number of unrelated calls. Preserve their instruction bytes.
    images = wasm.Static(set(), set(), views=set(), longest=160)
    body = linked(reader, {j: bodies[j] for j in (RESOLVER, cg)}, images=images)
    assert body.calls.count([cg, 3]) == 3 and body.code.count(f"callee{cg}()") == 3
    assert (82699, len(MESSAGE)) in images.views
    image = module.image(82699, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    return body.declaration(i) + sections(body.code, i, image), dict(entry, image=image)


def audit(proof, book, raw, entry):
    caller, target = entry["address"], entry["callers"][0]["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", target)}
    field = "Target_3a_address__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticAddress_3a_"
    used = reached(proof, [prefix + "split"])
    assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_address__close",
            "Target_3a_address__exit", prefix + "other", prefix + "invoke"} <= used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticAddressLink_3a_" + law])
        assert {"DiagnosticAddressLink_3a_linked", "DiagnosticAddressLink_3a_receive",
                "DiagnosticFailure_3a_pop", "DiagnosticFailure_3a_through", "DiagnosticFailure_3a_passed",
                "DiagnosticCall_3a_passed", "Record_3a_recorded", "Wasm_3a_exec",
                "DiagnosticAvailable_3a_data", field} <= used
        assert {prefix + k for k in ("frame", "tested", "missing", "copied", "serial",
                                     "sent", "forwarded", "delivered")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 48, 32), (83, 28, 32), (104, 34, 30), (113, 3, 4), (115, 0, 1),
                         (116, 0x59, 0x5a), (118, 0, 1), (120, 0, 1), (124, 2, 1), (128, 3, 4),
                         (132, 0x8b, 0x8c), (133, 0x86, 0x87), (137, 4, 5), (141, 11, 10),
                         (149, 37, 36), (157, 0xe1, 0xe2), (173, 0x45, 0x50), (175, 0, 1),
                         (185, 0xe2, 0xe1), (216, 1, 0), (219, 36, 37), (221, 19, 20),
                         (223, 20, 19), (225, 0xcf, 0xd0), (229, 1, 0), (11345, 30, 31)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited cg_address at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticAddress_3a_"
    edits = []
    for step, part, op, old, new in (
            ("frame", "frame", "Small32", 48, 32),
            ("frame", "frame", "Small32", 28, 30),
            ("frame", "frame", "Small32", 34, 32),
            ("tested", "sign", "Get", 3, 1),
            ("tested", "sign", "Const64", 0, 1),
            ("copied", "args", "Get", 0, 1),
            ("copied", "args", "Get", 2, 0),
            ("copied", "args", "Get", 3, 1),
            ("copied", "args", "Set", 36, 37),
            ("copied", "args", "Set", 37, 36),
            ("copied", "args", "Set", 19, 20),
            ("copied", "args", "StaticView", 11, 12),
            ("copied", "args", "Set", 20, 19),
            ("copied", "args", "Set", 38, 37),
            ("serial", "parallel", "Small32", 97, 98),
            ("serial", "parallel", "BrIf", 0, 1),
            ("sent", "send", "Get", 36, 37),
            ("sent", "send", "Get", 19, 20),
            ("sent", "send", "Get", 20, 19)):
        edits.append((step, part, number(op, old), number(op, new)))
    edits.extend([("tested", "sign", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
                  ("missing", "jump", ".Wasm_3a_BrIf", ".Wasm_3a_Br")])
    baseline(prefix + "delivered")
    for step, part, old, new in edits:
        piece = "Target_3a_address__" + part
        assert proof[piece].count(old) == 1, (step, piece)
        reject(prefix + step, piece, proof[piece].replace(old, new), part)
