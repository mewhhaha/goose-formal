"""The optional-reference diagnostic in the recursive print dispatcher."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "wasm: printing an optional reference requires narrowing"


def source(printer, root, reporter):
    n, edits = printer.nodes, []
    shape = Operands(printer, "optional reference", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and fn["left"] == -1 and printer.text(fn) == "cg_print"
           and printer.symbols[fn["symbol"]]["node"] == root, "changed print declaration")
    p, _, f, ty, _, node = shape.params(fn, ["&Program", "&CgModule", "&CgBody", "i64", "i64", "i64"])
    decl, check = shape.statements(n[fn["right"]])[:2]
    expect(decl["kind"] == 10 and decl["type_id"] == 5 and printer.symbols[decl["symbol"]]["owner"] == root,
           "expected a local for the type kind")
    query, (program, index) = shape.call(n[decl["right"]], "cg_type_kind", 5)
    shape.ref(program, p)
    shape.ref(index, ty)
    kinds, key = shape.params(query, ["&Program", "i64"])

    # Check the helper inlined by the compiler, including the signed
    # comparisons before the type lookup.
    guard, read = shape.statements(n[query["right"]])
    condition, exit_node = shape.branch(guard)
    lower, upper = shape.pair(condition, 53)
    signed, zero = shape.pair(lower, 39)
    shape.ref(signed, key)
    shape.op(zero, 12, 0, 5)
    high, length = shape.pair(upper, 42)
    shape.ref(high, key)
    label = n[length["left"]]
    expect(label["symbol"] == length["symbol"] >= 0, "missing type count")
    builtin = printer.symbols[label["symbol"]]
    expect(length["kind"] == 20 and length["type_id"] == 5 and label["kind"] == 17
           and printer.text(label) == printer.tokens[builtin["name_token"]]["text"] == "len"
           and builtin["scope"] == -2 and builtin["node"] == -1, "wrong type count")
    table, = printer.chain(length["first"])
    shape.type_table(table, kinds)
    shape.constant(shape.returns(exit_node, query), "TY_UNKNOWN", 0)
    shape.type_field(shape.returns(read, query), kinds, key, 0, "kind", 0)
    edits.extend([(decl, "kind", 4), (length, "type_id", 4), (label, "symbol", -1),
                  (signed, "type_id", 4), (high, "type_id", 4), (zero, "type_id", 4)])

    kind, ref = shape.pair(n[check["left"]], 37)
    shape.ref(kind, decl)
    shape.constant(ref, "TY_REF", 7)
    optional = shape.statements(n[check["right"]])[0]
    for branch in (check, optional):
        expect(branch["kind"] == 27 and branch["third"] == -1, "wrong optional reference branch")
        edits.extend([(branch, "kind", 28), (branch, "third", branch["right"])])
    masked, none = shape.pair(n[optional["left"]], 38)
    shape.op(none, 12, 0, 5)
    flags, bit = shape.pair(masked, 49, 5)
    shape.type_field(flags, p, ty, 5, "flags", 40)
    shape.constant(bit, "TF_OPTIONAL", 2)
    actions = shape.statements(n[optional["right"]])
    expect(len(actions) == 2, "expected a report followed by a return")
    call, stop = actions
    callee, (owner, body, original, message) = shape.call(call, "cg_body_fail", 0)
    expect(callee["id"] == reporter, "wrong print reporter")
    shape.ref(owner, p)
    shape.ref(body, f)
    shape.ref(original, node)
    expect(message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"'
           and message["type_id"] == 12 and message["integer"] == 0, "wrong print message")
    expect(stop["kind"] == 33 and stop["first"] == -1 and stop["symbol"] == fn["symbol"],
           "wrong print return")
    edits.extend([(call, "next", -1), (call, "type_id", 1), (message, "kind", 12),
                  (message, "token", original["token"]), (message, "integer", 1),
                  (stop, "symbol", -1), (stop, "first", original["id"])])
    # The helper and the caller read the same physical types field.
    return list({(row["id"], key, wrong): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(printer, root, reporter):
    for row, key, wrong in source(printer, root, reporter):
        with altered(row, key, wrong):
            try:
                source(printer, root, reporter)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited optional reference at {row['id']}.{key}")


def sections(code, i, image):
    def block(ops, at):
        tag, contents = ops[at]
        assert tag == "W.Block"
        return pm.sequence(contents[0])

    top = pm.sequence(pm.parse(code))
    inner = block(top, 50)
    kind = block(inner, 6)
    ref = block(inner, 7)
    optional = block(ref, 4)
    call = block(optional, 55)
    assert [len(row) for row in (top, inner, kind, ref, optional, call)] == [53, 23, 36, 77, 57, 5]
    assert call[4][0] == "W.Call"
    parts = {"frame": top[:50], "close": top[51:], "load": inner[:6], "range": block(kind, 0),
             "kind": kind[1:], "ref": ref[:4], "flags": optional[:45], "args": optional[45:55],
             "parallel": block(call, 0), "send": call[1:4], "exit": optional[56:]}
    extra = f"""
def print_code() -> W.Code:
  callee{i}()

def print_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef print_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, cg, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 127, 126, 126, 126]), b"") and entry["local_groups"] == [[6, "i64"], [15, "i32"]]
    # Keep the second diagnostic in the quoted suffix.
    images = wasm.Static(set(), set(), views=set(), longest=160)
    body = linked(reader, {j: bodies[j] for j in (RESOLVER, cg)}, images=images)
    assert body.calls.count([cg, 3]) == 2 and body.code.count(f"callee{cg}()") == 2
    assert (84178, len(MESSAGE)) in images.views
    image = module.image(84178, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    return body.declaration(i) + sections(body.code, i, image), dict(entry, image=image)


def audit(proof, book, raw, entry):
    caller, target = entry["print"], entry["callers"][0]["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", target)}
    field = "Target_3a_print__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticPrint_3a_"
    used = reached(proof, [prefix + "split"])
    assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_print__close",
            "Target_3a_print__exit", prefix + "plain", prefix + "other", prefix + "invoke"} <= used
    through = ("frame", "copied", "guarded", "indexed", "fetched", "read", "matched", "flagged",
               "required", "prepared", "serial", "sent", "forwarded", "optional__reference", "delivered")
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticPrintLink_3a_" + law])
        assert {"DiagnosticPrintLink_3a_linked", "DiagnosticFailure_3a_passed",
                "DiagnosticCall_3a_passed", "DiagnosticThread_3a_safe", "Record_3a_recorded",
                "DiagnosticAvailable_3a_data", field} <= used
        assert {prefix + k for k in through} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((3, 13, 14), (5, 40, 32), (73, 14, 13), (83, 2, 4),
                         (130, 0, 1), (132, 20, 21), (134, 3, 4), (136, 8, 9),
                         (140, 21, 22), (146, 8, 3), (148, 0, 1), (149, 83, 85),
                         (153, 1, 0), (156, 8, 3), (158, 20, 13), (160, 246, 245),
                         (166, 20, 24), (169, 4, 8), (180, 0, 4), (182, 24, 16),
                         (187, 22, 21), (190, 20, 16), (195, 22, 21), (210, 32, 31),
                         (212, 89, 87), (216, 0, 1), (218, 0, 1), (220, 6, 7),
                         (222, 21, 22), (226, 1, 0), (229, 20, 13), (237, 20, 16),
                         (251, 0, 4), (258, 20, 21), (261, 20, 16), (281, 9, 10),
                         (283, 9, 8), (286, 8, 3), (289, 180, 188), (291, 108, 106),
                         (294, 180, 188), (311, 0, 8), (313, 6, 7), (315, 21, 22),
                         (319, 0, 1), (324, 6, 7), (326, 7, 6), (327, 82, 81),
                         (329, 0, 1), (333, 0, 1), (341, 20, 16), (355, 0, 8),
                         (362, 20, 21), (365, 20, 16), (385, 8, 9), (387, 3, 4),
                         (391, 32, 31), (393, 90, 88), (408, 3, 4), (411, 180, 188),
                         (413, 108, 106), (416, 180, 188), (422, 40, 32), (438, 2, 4),
                         (439, 131, 132), (441, 0, 1), (442, 82, 81), (445, 0, 1),
                         (447, 0, 1), (449, 20, 21), (451, 2, 1), (453, 21, 22),
                         (455, 5, 4), (457, 8, 9), (459, 210, 209), (463, 240, 224),
                         (466, 9, 8), (470, 22, 21), (476, 21, 20), (484, 225, 226),
                         (499, 0, 1), (502, 0, 1), (512, 226, 225), (523, 1, 0),
                         (537, 0, 1), (539, 22, 21), (543, 1, 0), (546, 20, 21),
                         (548, 8, 9), (550, 9, 8), (552, 207, 225), (556, 2, 1),
                         (4611, 207, 225), (4616, 13, 14)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited cg_print at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticPrint_3a_"
    edits = []
    for step, part, op, old, new in (
            ("frame", "frame", "Small32", 40, 32),
            ("frame", "frame", "Tee", 14, 15),
            ("copied", "load", "Get", 0, 1),
            ("copied", "load", "Get", 3, 4),
            ("copied", "load", "Set", 20, 21),
            ("copied", "load", "Set", 8, 9),
            ("copied", "load", "Set", 21, 22),
            ("guarded", "range", "Get", 20, 13),
            ("guarded", "range", "Small32", 20, 16),
            ("guarded", "range", "Load32", 0, 4),
            ("guarded", "range", "Tee", 22, 23),
            ("guarded", "range", "Load32", 20, 16),
            ("guarded", "range", "BrIf", 0, 1),
            ("fetched", "kind", "Small32", 20, 16),
            ("fetched", "kind", "Load32", 0, 4),
            ("fetched", "kind", "Tee", 20, 21),
            ("fetched", "kind", "Load32", 20, 16),
            ("fetched", "kind", "Set", 9, 10),
            # Local 3 still contains the original type index, just like local 8.
            # Local 4 holds the caller's value instead.
            ("fetched", "kind", "Get", 8, 4),
            ("fetched", "kind", "Set", 6, 7),
            ("fetched", "kind", "Get", 21, 22),
            ("fetched", "kind", "Br", 0, 1),
            ("tested", "ref", "Get", 6, 7),
            ("tested", "ref", "Const64", 7, 6),
            ("tested", "ref", "BrIf", 0, 1),
            ("flagged", "flags", "Get", 0, 1),
            ("flagged", "flags", "Small32", 20, 16),
            ("flagged", "flags", "Load32", 0, 4),
            ("flagged", "flags", "Tee", 20, 21),
            ("flagged", "flags", "Load32", 20, 16),
            ("flagged", "flags", "Set", 8, 9),
            ("flagged", "flags", "Small32", 40, 32),
            ("flagged", "flags", "Const64", 2, 4),
            ("flagged", "flags", "Const64", 0, 1),
            ("flagged", "flags", "BrIf", 0, 1),
            ("prepared", "args", "Get", 0, 1),
            ("prepared", "args", "Get", 2, 1),
            ("prepared", "args", "Get", 5, 4),
            ("prepared", "args", "StaticView", 82, 81),
            ("prepared", "args", "Set", 9, 8),
            ("prepared", "args", "Set", 22, 23),
            ("serial", "parallel", "Small32", 97, 98),
            ("serial", "parallel", "BrIf", 0, 1),
            ("sent", "send", "Get", 20, 21),
            ("sent", "send", "Get", 8, 9),
            ("sent", "send", "Get", 9, 8)):
        edits.append((step, part, number(op, old), number(op, new)))
    edits.extend([("guarded", "range", ".Wasm_3a_LtS64", ".Wasm_3a_GtS64"),
                  ("guarded", "range", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
                  ("fetched", "kind", ".Wasm_3a_Mul32", ".Wasm_3a_Add32"),
                  ("tested", "ref", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64"),
                  ("flagged", "flags", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                  ("flagged", "flags", ".Wasm_3a_Mul32", ".Wasm_3a_Add32"),
                  ("flagged", "flags", ".Wasm_3a_And64", ".Wasm_3a_Or64"),
                  ("flagged", "flags", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64")])
    baseline(prefix + "delivered")
    for step, part, old, new in edits:
        piece = "Target_3a_print__" + part
        assert proof[piece].count(old) == 1, (step, piece, old[:52])
        reject(prefix + step, piece, proof[piece].replace(old, new), part)
