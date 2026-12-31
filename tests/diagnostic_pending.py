"""Check the first reporting site of check_complete_pending and its guard."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
import diagnostic_reindex as indexer
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "cannot infer the element type of this array from this value"
LATER = "reusable pools require fixed-size elements"


def source(printer, root, diagnose, reindex):
    """Match the checked operands in all five clauses, including both nested reads."""
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    fn = n[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "check_complete_pending" and fn["left"] == -1
           and symbols[fn["symbol"]]["node"] == root, "wrong pending check")
    params = chain(fn["first"])
    expect([printer.text(p) for p in params] == ["p", "c", "receiver", "array", "element", "token"]
           and [printer.type(p["type_id"]) for p in params] == ["&Program", "&Checker"] + ["i64"] * 4
           and all(p["kind"] == 4 for p in params), "changed pending inputs")
    p, _, _, array, element, token = params
    changes = []

    def binding(ref, decl):
        symbol = symbols[decl["symbol"]]
        expect(ref["kind"] == 17 and ref["symbol"] == decl["symbol"] and symbol["node"] == decl["id"]
               and symbol["owner"] == root and ref["type_id"] == decl["type_id"] == symbol["type_id"],
               "wrong pending argument")

    def deref(expr):
        ref = n[expr["left"]]
        ptr = types[ref["type_id"]]
        expect(expr["kind"] == 18 and expr["integer"] == 23 and ptr["kind"] == 7
               and ptr["size"] == 4 and ptr["element"] == expr["type_id"], "wrong pending reference")
        return ref

    def field(expr, size, ordinal, name, offset):
        base = n[expr["left"]]
        layout = types[base["type_id"]]
        decl = chain(layout["first"])[ordinal]
        expect(layout["kind"] == 8 and layout["size"] == size and decl["kind"] == 6 and printer.text(decl) == name
               and decl["integer"] == offset and expr["kind"] == 21 and expr["symbol"] == decl["id"]
               and expr["type_id"] == decl["type_id"], "wrong pending field " + name)
        return base, decl

    def split(expr, op, ty):
        a, b = n[expr["left"]], n[expr["right"]]
        expect(expr["kind"] == 19 and expr["integer"] == op and expr["type_id"] == 1
               and a["type_id"] == b["type_id"] == ty, "wrong pending predicate")
        changes.append((expr, "integer", {52: 53, 53: 52, 39: 40, 37: 38}[op]))
        return a, b

    def zero(expr):
        expect(expr["kind"] == 12 and expr["integer"] == 0, "wrong pending lower bound")
        changes.append((expr, "integer", 1))

    def test(expr, ordinal, constant, value):
        access, limit = split(expr, 37 if constant else 39, 5)
        if constant:
            sym = symbols[limit["symbol"]]
            decl = n[sym["node"]]
            init = n[decl["right"]]
            expect(limit["kind"] == 17 and sym["owner"] == -1 and sym["scope"] == 0
                   and decl["kind"] == 10 and decl["flags"] == 256 and decl["symbol"] == limit["symbol"]
                   and printer.text(limit) == printer.text(decl) == constant and init["kind"] == 12
                   and init["integer"] == value and init["type_id"] == 5, "wrong type discriminator")
            changes.append((init, "integer", value + 1))
        else:
            zero(limit)
        index, member = field(access, 180, ordinal, ("kind", "element")[ordinal], 8 * ordinal)
        data = n[index["left"]]
        expect(index["kind"] == 22 and index["type_id"] == types[data["type_id"]]["element"]
               and printer.type(data["type_id"]) == "[..]Type#180", "wrong type lookup")
        binding(n[index["right"]], element)
        program, table = field(deref(data), 374, 5, "types", 20)
        binding(deref(program), p)
        changes.append((n[index["right"]], "symbol", array["symbol"]))
        return table, member

    body = n[fn["right"]]
    branch = n[body["first"]]
    expect(body["kind"] == 11 and branch["kind"] == 27 and branch["third"] == -1 and branch["next"] >= 0,
           "expected first pending guard")
    sign, clauses = n[branch["left"]], []
    for _ in range(4):
        sign, clause = split(sign, 53, 1)
        clauses.append(clause)
    left, right = split(sign, 39, 5)
    binding(left, element)
    zero(right)
    ref_test, array_test, function_test, void_test = clauses
    table, kind = test(void_test, 0, "TY_VOID", 1)
    test(function_test, 0, "TY_FN", 10)
    first, second = split(array_test, 52, 1)
    test(first, 0, "TY_ARRAY", 5)
    _, nested = test(second, 1, None, 0)
    first, second = split(ref_test, 52, 1)
    test(first, 0, "TY_REF", 7)
    test(second, 1, "TYPE_VOID", 0)
    arm = n[branch["right"]]
    call, stop = chain(arm["first"])
    name = n[call["left"]]
    expect(arm["kind"] == 11 and call["kind"] == 20 and call["type_id"] == 0 and name["kind"] == 17
           and printer.text(name) == "diagnose" and name["symbol"] == call["symbol"] == n[diagnose]["symbol"]
           and symbols[name["symbol"]]["node"] == diagnose, "wrong pending report")
    owner, pos, message = chain(call["first"])
    binding(owner, p)
    binding(pos, token)
    expect(message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"'
           and [a["type_id"] for a in [owner, pos, message]]
           == [a["type_id"] for a in chain(n[diagnose]["first"])], "wrong pending message")
    expect(stop["kind"] == 33 and stop["symbol"] == fn["symbol"] and stop["left"] == -1
           and stop["first"] == -1, "missing early return")
    store = n[branch["next"]]
    expect(store["kind"] == 36 and store["integer"] == 36 and store["type_id"] == 0,
           "expected destination assignment")
    binding(n[store["right"]], element)
    dest, _ = field(n[store["left"]], 180, 1, "element", 8)
    data = n[dest["left"]]
    expect(dest["kind"] == 22 and dest["type_id"] == types[data["type_id"]]["element"]
           and printer.type(data["type_id"]) == "[..]Type#180", "wrong destination lookup")
    binding(n[dest["right"]], array)
    program, _ = field(deref(data), 374, 5, "types", 20)
    binding(deref(program), p)
    changes.extend(((store, "integer", 37), (n[store["right"]], "symbol", array["symbol"]),
                    (n[dest["right"]], "symbol", element["symbol"]),
                    (n[store["left"]], "symbol", kind["id"])))
    handoff = n[store["next"]]
    callee = n[handoff["left"]]
    expect(handoff["kind"] == 20 and handoff["type_id"] == 0 and callee["kind"] == 17
           and printer.text(callee) == "type_reindex" and callee["symbol"] == handoff["symbol"] == n[reindex]["symbol"]
           and symbols[callee["symbol"]]["node"] == reindex, "wrong call after assignment")
    program, index = chain(handoff["first"])
    binding(program, p)
    binding(index, array)
    changes.extend(((handoff, "symbol", call["symbol"]), (program, "symbol", token["symbol"]),
                    (index, "symbol", element["symbol"])))
    return changes + [(branch, "third", branch["right"]), (left, "symbol", array["symbol"]),
                      (table, "integer", 16), (kind, "integer", 8), (nested, "integer", 0),
                      (call, "symbol", fn["symbol"]), (owner, "symbol", token["symbol"]),
                      (pos, "symbol", element["symbol"]), (printer.tokens[message["token"]], "text", f'"{LATER}"'),
                      (stop, "symbol", call["symbol"])]


def origin(printer, root, diagnose, reindex):
    for row, key, wrong in source(printer, root, diagnose, reindex):
        with altered(row, key, wrong):
            try:
                source(printer, root, diagnose, reindex)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited check_complete_pending at {row['id']}.{key}")


def quoted(module, i, diagnose, bodies, linked):
    prefix, child, child_body = indexer.quoted(module, bodies, linked)
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127] + [126] * 4), b"") and entry["local_groups"] == [[3, "i64"], [1, "i32"]]
    images = wasm.Static(set(), set(), views=set(), longest=len(MESSAGE))
    body = linked(reader, {**bodies, 184: (2, child_body)}, images=images)
    assert body.code.count("callee184()") == 1
    assert body.code.count(f"callee{diagnose}()") == 2
    assert images.views == {(50325, len(MESSAGE)), (50384, len(LATER))}
    image = module.image(50325, len(MESSAGE))
    later = module.image(50384, len(LATER))
    assert bytes(image["bytes"]) == MESSAGE.encode() and bytes(later["bytes"]) == LATER.encode()

    outer, = pm.sequence(pm.parse(body.code))
    assert outer[0] == "W.Block"
    top = pm.sequence(outer[1][0])
    assert top[0][0] == "W.Block"
    inside = pm.sequence(top[0][1][0])
    assert len(inside) == 14 and inside[12][0] == "W.Call"
    assert all(x[0] == "W.If32" for x in inside[3:7])
    parts = dict(sign=inside[:3], void=inside[3:4], function=inside[4:5], array=inside[5:6],
                 ref=inside[6:7], decide=inside[7:9], args=inside[9:12], early=inside[13:], rest=top[1:])
    assert top[23][0] == "W.IfVoid" and top[44][1][0][0] == "W.Store64"
    parts.update(destination=top[1:44], reindex=top[45:])
    assert top[47][0] == "W.Call"
    parts.update(after=top[48:])
    extra = f"""
def pending_code() -> W.Code:
  callee{i}()

def pending_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}

def pending_later() -> List<&2,Nat>:
  {wasm.byte_list(later["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef pending_{part}() -> W.Code:\n  {term}\n"
    return prefix + body.declaration(i) + extra, dict(entry, image=image, later=later, indexer=child)


def audit(proof, book, raw, entry):
    caller = entry["pending"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", entry["function_index"]), ("callee", 184)}
    prefix = "DiagnosticPending_3a_"
    path = "DiagnosticPendingPath_3a_"
    link = "DiagnosticPendingLink_3a_"
    target = "Target_3a_pending__"
    for role, key in (("text", "image"), ("later", "later")):
        name = target + role
        assert proof[name] == f"{name} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller[key]["bytes"]))
    assert {f"Target_3a_callee{i}", "Target_3a_diagnose", "CallerTarget_3a_code",
            target + "early", target + "rest", prefix + "guard"} <= reached(proof, [prefix + "split"])
    assert {prefix + "split", prefix + "start", prefix + "one", "Wasm_3a_exec",
            "DiagnosticThreadExit_3a_short"} <= reached(proof, [path + "trapped"])
    assert {prefix + "split", path + "outer", path + "checked", target + "rest"} <= reached(proof, [path + "falls"])
    dest = "DiagnosticDestination_3a_"
    for law in ("trapped", "operands"):
        assert {path + "falls", dest + "fetched", dest + "split", dest + "write",
                target + "destination", target + "reindex"} <= reached(proof, [dest + law])
    assert {"DiagnosticThreadExit_3a_short"} <= reached(proof, [dest + "trapped"])
    assert {"DiagnosticThread_3a_safe", dest + "ready"} <= reached(proof, [dest + "operands"])
    store = "DiagnosticPendingStore_3a_"
    assert {store + role for role in ("split", "updated", "write", "skipped")} <= reached(proof, [store + "assigned"])
    assert {path + "checked", "ListLinks_3a_allowed", "Semantics_3a_replaced", "Wasm_3a_exec",
            target + "after", target + "destination", prefix + "state"} <= reached(proof, [store + "assigned"])
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [link + law])
        assert {link + "connected", path + "chosen", "DiagnosticCall_3a_passed",
                "Wasm_3a_exec", "Record_3a_recorded", target + "text", target + "args"} <= used
        assert {prefix + name for name in ("path", "start", "one", "two", "three", "four")} <= used
        assert {path + name for name in ("checked", "signed", "positive", "functions", "arrays", "reference",
                                         "is__void", "is__fn", "item", "second", "bounded", "read", "last")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 4, 3), (8, 0x53, 0x54), (12, 1, 0), (23, 20, 16), (75, 0x5a, 0x58),
                         (93, 0xb4, 0xb0), (117, 1, 0), (118, 0x51, 0x52), (123, 1, 0),
                         (186, 0x5a, 0x58), (228, 10, 7), (229, 0x51, 0x52), (234, 1, 0),
                         (297, 0x5a, 0x58), (339, 5, 7), (340, 0x51, 0x52), (400, 8, 7), (408, 0xb4, 0xb0),
                         (419, 8, 16), (436, 0x53, 0x54), (439, 0, 1), (445, 1, 0),
                         (508, 0x5a, 0x58), (550, 7, 5), (551, 0x51, 0x52), (611, 8, 7), (630, 8, 16),
                         (647, 0x51, 0x52), (650, 0, 1), (653, 0x45, 0x50), (655, 0, 1),
                         (657, 0, 1), (659, 5, 4), (661, 0x95, 0x96), (668, 0x86, 0x87), (671, 1, 0),
                         (674, 0, 1), (682, 20, 16), (728, 3, 4), (734, 0x5a, 0x58),
                         (741, 0x84, 0x83), (749, 3, 4), (752, 0xb4, 0xb0), (763, 8, 0), (773, 4, 3),
                         (785, 0x37, 0x36), (789, 0, 1), (791, 3, 4), (793, 0xb8, 0xb9), (910, 0x95, 0x96),
                         (923, 0x8c, 0x8d), (966, 0xef, 0xee), (990, 0xd0, 0xd1), (997, 0x86, 0x87), (1001, 0, 1)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited check_complete_pending at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticPending_3a_"
    path = "DiagnosticPendingPath_3a_"
    target = "Target_3a_pending__"
    dest = "DiagnosticDestination_3a_"
    store = "DiagnosticPendingStore_3a_"
    edits = [(store + "write", store + "assign", ".Wasm_3a_Store64", ".Wasm_3a_StoreByte"),
             (store + "write", store + "assign", number("Get", 0), number("Get", 1)),
             (store + "write", store + "assign", number("Get", 3), number("Get", 4)),
             (store + "split", target + "after", number("StaticView", 80), number("StaticView", 21))]
    for goal, part, op, old, new in (
            (dest + "fetched", "destination", "Small32", 20, 16),
            (dest + "fetched", "destination", "Get", 4, 5),
            (dest + "fetched", "destination", "Set", 9, 8),
            (prefix + "start", "sign", "Get", 4, 3),
            (prefix + "one", "void", "Small32", 20, 16),
            (prefix + "one", "void", "Const64", 1, 0),
            (prefix + "two", "function", "Const64", 10, 1),
            (prefix + "three", "array", "Const64", 5, 7),
            (prefix + "three", "array", "Set", 8, 7),
            (prefix + "four", "ref", "Const64", 7, 5),
            (prefix + "four", "ref", "Const64", 0, 1),
            (path + "read", "decide", "BrIf", 0, 1),
            (path + "read", "args", "Get", 0, 1),
            (path + "read", "args", "Get", 5, 4),
            (path + "read", "args", "StaticView", 21, 22),
            (prefix + "split", "early", "Br", 1, 0),
            (prefix + "split", "rest", "StaticView", 80, 21)):
        edits.append((goal, target + part, number(op, old), number(op, new)))
    edits.extend([(prefix + "start", target + "sign", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
                  (prefix + "one", target + "void", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                  (prefix + "two", target + "function", ".Wasm_3a_Eq64", ".Wasm_3a_Ne64"),
                  (prefix + "three", target + "array", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
                  (prefix + "four", target + "ref", ".Wasm_3a_False32", ".Wasm_3a_True32")])
    for goal, offset, col in (("one", 0, 0), ("three", 8, 1)):
        old = number("Column", offset) + " (" + kernel.nat(col) + ","
        new = number("Column", offset) + " (" + kernel.nat(1 - col) + ","
        edits.append((prefix + goal, prefix + "types", old, new))
    edits.extend([(dest + "fetched", target + "destination", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                  (dest + "split", dest + "write", ".Wasm_3a_Store64", ".Wasm_3a_StoreByte")])
    baseline(*(sorted({goal for goal, *_ in edits})))
    for goal, piece, old, new in edits:
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
    # The first constants select the stride and field. Later copies
    # pass widths to the resolver. Edit only the arithmetic operands.
    piece = target + "destination"
    for op, value, wrong, count in (("Get", 3, 4, 2), ("Small32", 180, 176, 2), ("Small32", 8, 16, 3)):
        before = number(op, value)
        assert proof[piece].count(before) == count
        changed = proof[piece].replace(before, number(op, wrong), 1)
        reject(dest + "fetched", piece, changed, piece)
