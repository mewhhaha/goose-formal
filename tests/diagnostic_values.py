"""A scalar control result is missing at the serial cg_set_values entry."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "wasm: missing control result"


def source(printer, root, count, reporter):
    n, edits = printer.nodes, []
    shape = Operands(printer, "control result", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and fn["left"] == -1 and printer.text(fn) == "cg_set_values"
           and printer.symbols[fn["symbol"]]["node"] == root, "changed result declaration")
    p, _, f, first, ty, _, node = shape.params(fn, ["&Program", "&CgModule", "&CgBody"] + ["i64"] * 4)
    decl, discard, missing = shape.statements(n[fn["right"]])[:3]
    expect(decl["kind"] == 10 and decl["type_id"] == 5 and printer.symbols[decl["symbol"]]["owner"] == root,
           "expected a local for the result count")
    helper, (program, index) = shape.call(n[decl["right"]], "cg_result_count", 5)
    expect(helper["id"] == count, "changed result counter")
    shape.ref(program, p)
    shape.ref(index, ty)
    owner, key = shape.params(helper, ["&Program", "i64"])
    chain, void, scalar = shape.statements(n[helper["right"]])[:3]
    # The scalar proof skips the explicit list and returns before the tuple walk.
    for branch in (chain, discard, missing):
        expect(branch["kind"] == 27 and branch["third"] == -1, "wrong control result branch")
        edits.extend([(branch, "kind", 28), (branch, "third", branch["right"])])
    left, minus = shape.pair(n[chain["left"]], 41)
    shape.ref(left, key)
    shape.op(minus, 18, 22, 5)
    shape.op(n[minus["left"]], 12, 2, 5)
    for branch, op, name, kind, value in ((void, 37, "TY_VOID", 1, 0), (scalar, 38, "TY_TUPLE", 13, 1)):
        cond, result = shape.branch(branch)
        read, constant = shape.pair(cond, op)
        query, (source, arg) = shape.call(read, "cg_type_kind", 5)
        shape.ref(source, owner)
        shape.ref(arg, key)
        shape.type_kind(query)
        shape.constant(constant, name, kind)
        shape.op(shape.returns(result, helper), 12, value, 5)

    for branch, op, ref in ((discard, 37, decl), (missing, 39, first)):
        left, zero = shape.pair(n[branch["left"]], op)
        shape.ref(left, ref)
        shape.op(zero, 12, 0, 5)
    edits.append((decl, "kind", 4))
    actions = shape.statements(n[missing["right"]])
    expect(len(actions) == 2, "expected a report followed by a return")
    call, stop = actions
    callee, (owner, body, original, message) = shape.call(call, "cg_body_fail", 0)
    expect(callee["id"] == reporter, "wrong result reporter")
    shape.ref(owner, p)
    shape.ref(body, f)
    shape.ref(original, node)
    expect(message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"'
           and message["type_id"] == 12 and message["integer"] == 0, "wrong result message")
    expect(stop["kind"] == 33 and stop["first"] == -1 and stop["symbol"] == fn["symbol"],
           "wrong result return")
    edits.extend([(call, "next", -1), (call, "type_id", 1), (message, "kind", 12),
                  (message, "token", original["token"]), (message, "integer", 1),
                  (stop, "symbol", -1), (stop, "first", original["id"])])
    # The two inlined calls share the definition of cg_type_kind.
    return list({(row["id"], key, wrong): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(printer, root, count, reporter):
    for row, key, wrong in source(printer, root, count, reporter):
        with altered(row, key, wrong):
            try:
                source(printer, root, count, reporter)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited control result at {row['id']}.{key}")


def sections(code, count, i, helper, image):
    def block(ops, at):
        tag, contents = ops[at]
        assert tag == "W.Block"
        return pm.sequence(contents[0])

    top = pm.sequence(pm.parse(code))
    inner = block(top, 37)
    zero = block(inner, 4)
    missing = block(inner, 5)
    fail = block(missing, 14)
    assert [len(row) for row in (top, inner, zero, missing, fail)] == [40, 16, 6, 16, 5]
    assert inner[2][0] == fail[4][0] == "W.Call"
    size = pm.sequence(pm.parse(count))
    main = block(size, 2)
    plain, void, tupled = [block(main, j) for j in range(3)]
    one, two = block(void, 6), block(tupled, 6)
    assert [len(row) for row in (size, main, plain, void, tupled, one, two)] == [6, 49, 14, 15, 15, 36, 36]
    parts = {
        "frame": top[:33], "offset": top[33:37], "args": inner[:2], "save": inner[3:4], "zero": zero[:4],
        "discard": zero[4:], "sign": missing[:4], "load": missing[4:14],
        "parallel": block(fail, 0), "send": fail[1:4], "exit": missing[15:], "close": top[38:],
        "sp": size[:2], "restore": size[3:], "mode": plain[:4], "chain": plain[4:],
        "first": void[:6], "range": block(one, 0), "kind": one[1:], "void": void[7:],
        "second": tupled[:6], "again": block(two, 0), "read": two[1:], "tuple": tupled[7:],
        "list": main[3:],
    }
    extra = f"""
def values_code() -> W.Code:
  callee{i}()

def values_helper() -> W.Immediate:
  {wasm.groups(helper)}

def values_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef values_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, helper, cg, bodies, linked):
    known = {j: bodies[j] for j in (RESOLVER, cg)}
    reader, abi, counter = module.body(helper)
    assert abi == (bytes([127, 126]), bytes([126])) and counter["local_groups"] == [[6, "i64"], [4, "i32"]]
    size = linked(reader, known)
    assert set(map(tuple, size.calls)) == {(RESOLVER, 2)}
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127] * 3 + [126] * 4), b"") and entry["local_groups"] == [[18, "i64"], [25, "i32"]]
    images = wasm.Static(set(), set(), views=set(), longest=160)
    body = linked(reader, {**known, helper: (2, size)}, images=images)
    assert body.calls.count([helper, 2]) == 1 and body.code.count(f"callee{helper}()") == 1
    # Keep the second call in the unexecuted arity-mismatch suffix.
    assert body.calls.count([cg, 3]) == 2 and body.code.count(f"callee{cg}()") == 2
    assert (83653, len(MESSAGE)) in images.views
    image = module.image(83653, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    code = size.declaration(helper) + "\n\n" + body.declaration(i)
    return code + sections(body.code, size.code, i, helper, image), dict(entry, counter=counter, image=image)


def audit(proof, book, raw, entry):
    caller, target = entry["values"], entry["callers"][0]["function_index"]
    i = caller["function_index"]
    child = caller["counter"]
    helper = child["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    kernel.audit_encoding(book, raw, child, helper, functions)
    assert functions[helper][1] == {("callee", RESOLVER)}
    assert functions[i][1] == {("callee", RESOLVER), ("callee", target), ("callee", helper)}
    field = "Target_3a_values__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticValues_3a_"
    budget = reached(proof, [prefix + "budget"])
    assert {"Wasm_3a_allowance", "Target_3a_values__code", f"Target_3a_callee{i}"} <= budget
    used = reached(proof, [prefix + "split"])
    assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_values__close",
            "Target_3a_values__exit", f"Target_3a_callee{helper}", prefix + "rest", prefix + "invoke"} <= used
    through = ("frame", "addressed", "loaded", "sp", "tested", "copied__first", "copied__again",
               "guarded", "indexed", "fetched", "read", "void", "tuple", "count__split", "returned", "arity",
               "called", "nonzero", "sign", "prepared", "serial", "sent", "forwarded", "delivered")
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticValuesLink_3a_" + law])
        assert {"DiagnosticValuesLink_3a_linked", "DiagnosticFailure_3a_passed",
                "DiagnosticCall_3a_passed", "DiagnosticThread_3a_inside", "Record_3a_recorded",
                "DiagnosticAvailable_3a_data", field} <= used
        assert {prefix + k for k in through} <= used

    def edits(info, changes):
        start = info["instruction_offset"]
        for at, old, new in changes:
            changed = bytearray(raw)
            assert changed[start + at] == old
            changed[start + at] = new
            try:
                kernel.audit_encoding(book, changed, info, info["function_index"])
            except ValueError as exc:
                assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
            else:
                raise AssertionError(f"accepted edited control result call or helper at {at}")

    edits(caller, ((3, 38, 39), (5, 200, 192), (9, 39, 38), (74, 39, 38), (78, 38, 39), (84, 195, 194),
                   (92, 134, 138), (100, 201, 200), (106, 38, 39), (108, 140, 136), (112, 43, 42), (116, 0, 1),
                   (118, 4, 5), (123, 11, 12), (127, 11, 12), (129, 0, 1), (130, 82, 81), (132, 0, 1),
                   (160, 3, 4), (162, 0, 1), (163, 89, 87), (165, 0, 1), (167, 0, 1), (169, 44, 45), (171, 2, 1),
                   (173, 45, 44), (175, 6, 5), (177, 12, 11), (179, 197, 196), (183, 192, 176), (186, 13, 12),
                   (190, 46, 45), (196, 45, 44), (198, 233, 232), (204, 225, 226), (208, 1, 2), (213, 1, 2),
                   (219, 0, 1), (222, 0, 1), (232, 226, 225), (243, 1, 0), (257, 0, 1), (263, 1, 0),
                   (266, 44, 45), (268, 12, 11), (270, 13, 12), (272, 207, 225), (276, 1, 0), (13943, 207, 225)))
    edits(child, ((3, 8, 9), (9, 1, 2), (11, 126, 127), (12, 85, 83), (14, 0, 1), (167, 0, 8), (169, 9, 10),
                  (171, 1, 2), (173, 5, 4), (177, 10, 11), (183, 5, 3), (185, 0, 1), (186, 83, 85), (190, 1, 0),
                  (193, 5, 2), (195, 9, 10), (197, 246, 245), (203, 20, 16), (206, 4, 8), (211, 4, 8),
                  (217, 0, 4), (219, 24, 16), (224, 11, 9), (227, 20, 16), (235, 0, 4), (247, 32, 31),
                  (249, 89, 87), (253, 0, 1), (255, 0, 1), (257, 3, 5), (263, 1, 0), (266, 9, 10), (274, 20, 16),
                  (288, 0, 4), (290, 24, 16), (295, 9, 10), (298, 20, 16), (306, 0, 4), (318, 6, 2), (320, 6, 2),
                  (323, 5, 2), (326, 180, 188), (328, 108, 106), (331, 180, 188), (337, 8, 4), (342, 8, 4),
                  (348, 0, 8), (350, 3, 2), (356, 0, 1), (359, 3, 4), (361, 1, 2), (362, 81, 82), (365, 0, 1),
                  (367, 0, 1), (369, 2, 4), (371, 1, 0), (376, 0, 8), (378, 9, 10), (380, 1, 2), (382, 3, 5),
                  (386, 10, 11), (392, 3, 4), (394, 0, 1), (395, 83, 85), (399, 1, 0), (402, 3, 2), (404, 9, 10),
                  (406, 246, 245), (412, 20, 16), (415, 4, 8), (420, 4, 8), (426, 0, 4), (428, 24, 16),
                  (433, 11, 9), (436, 20, 16), (444, 0, 4), (456, 32, 31), (458, 89, 87), (462, 0, 1),
                  (464, 0, 1), (466, 4, 5), (472, 1, 0), (475, 9, 10), (483, 20, 16), (497, 0, 4), (499, 24, 16),
                  (504, 9, 10), (507, 20, 16), (515, 0, 4), (527, 5, 2), (529, 5, 2), (532, 3, 2),
                  (535, 180, 188), (537, 108, 106), (540, 180, 188), (546, 8, 4), (551, 8, 4), (557, 0, 8),
                  (559, 4, 2), (565, 0, 1), (568, 4, 3), (570, 13, 12), (571, 82, 81), (574, 0, 1), (576, 1, 2),
                  (578, 2, 4), (580, 1, 0), (834, 8, 9), (838, 2, 3)))


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticValues_3a_"
    edits = []

    def changes(step, part, *items):
        for op, old, new in items:
            edits.append((step, part, number(op, old), number(op, new)))

    def compare(step, part, old, new):
        edits.append((step, part, ".Wasm_3a_" + old, ".Wasm_3a_" + new))

    changes("frame", "frame", ("Tee", 38, 39), ("Tee", 39, 38), ("Small32", 67, 66),
            ("Small32", 134, 138), ("Small32", 201, 200), ("Set", 42, 41))
    changes("addressed", "offset", ("Get", 38, 40), ("Groups", 12, 8), ("Set", 43, 42))
    changes("loaded", "args", ("Get", 0, 1), ("Get", 4, 5))
    changes("sp", "sp", ("Set", 8, 9))
    changes("tested", "mode", ("Get", 1, 2), ("BrIf", 0, 1))
    compare("tested", "mode", "GtS64", "LtS64")
    for step, loads, check, part, index, temporary, kind in (
            ("copied__first", "first", "range", "kind", 5, 6, 3),
            ("copied__again", "second", "again", "read", 3, 5, 4)):
        changes(step, loads, ("Get", 0, 8), ("Get", 1, 2), ("Set", 9, 10),
                ("Set", index, 2), ("Set", 10, 11))
        changes("guarded", check, ("Get", 9, 10), ("Small32", 20, 16), ("Load32", 0, 4),
                ("Get", 10, 11), ("Tee", 11, 9), ("Load32", 20, 16),
                ("Set", kind, 2), ("BrIf", 0, 1), ("Br", 1, 0))
        compare("guarded", check, "LtS64", "GtS64")
        compare("guarded", check, "GeS64", "GtS64")
        changes("fetched", part, ("Small32", 20, 16), ("Load32", 0, 4), ("Get", 10, 11),
                ("Tee", 9, 10), ("Load32", 20, 16), ("Set", temporary, 2),
                ("Get", temporary, 2), ("Get", index, 2), ("Set", kind, 2), ("Br", 0, 1))
        compare("fetched", part, "Mul32", "Add32")
    changes("void", "void", ("Get", 3, 2), ("Const64", 1, 2), ("BrIf", 0, 1),
            ("Const64", 0, 1), ("Set", 2, 4), ("Br", 1, 0))
    compare("void", "void", "Eq64", "Ne64")
    changes("tuple", "tuple", ("Get", 4, 2), ("Const64", 13, 12), ("BrIf", 0, 1),
            ("Const64", 1, 2), ("Set", 2, 4), ("Br", 1, 0))
    compare("tuple", "tuple", "Ne64", "Eq64")
    changes("returned", "restore", ("Get", 8, 9), ("Get", 2, 3))
    changes("nonzero", "zero", ("Get", 11, 12), ("Const64", 0, 1), ("BrIf", 0, 1))
    compare("nonzero", "zero", "Ne64", "Eq64")
    changes("sign", "sign", ("Get", 3, 4), ("Const64", 0, 1), ("BrIf", 0, 1))
    compare("sign", "sign", "GeS64", "GtS64")
    changes("prepared", "load", ("Get", 0, 1), ("Get", 2, 1), ("Get", 6, 5),
            ("Set", 44, 45), ("Set", 45, 44), ("Set", 12, 11), ("Set", 13, 12), ("Set", 46, 45))
    changes("serial", "parallel", ("Small32", 97, 98), ("BrIf", 0, 1))
    changes("sent", "send", ("Get", 44, 45), ("Get", 12, 11), ("Get", 13, 12))
    baseline(prefix + "delivered")
    for step, part, old, new in edits:
        piece = "Target_3a_values__" + part
        assert proof[piece].count(old) == 1, (step, piece, old[:52])
        reject(prefix + step, piece, proof[piece].replace(old, new), part)
