"""The first serial report for a yield outside a coroutine resume function."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "wasm: yield outside coroutine resume function"


def source(printer, root, reporter):
    n, types, edits = printer.nodes, printer.types, []
    shape = Operands(printer, "coroutine yield", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and fn["left"] == -1 and printer.text(fn) == "cg_coro_yield"
           and printer.symbols[fn["symbol"]]["node"] == root, "changed coroutine yield declaration")
    p, _, f, node = shape.params(fn, ["&Program", "&CgModule", "&CgBody", "i64"])
    row, inst, guard = shape.statements(n[fn["right"]])[:3]
    for decl in (row, inst):
        expect(decl["kind"] == 10 and printer.symbols[decl["symbol"]]["owner"] == root
               and n[decl["right"]]["type_id"] == decl["type_id"], "wrong yield binding")
        edits.append((decl, "kind", 4))
    ref = n[row["right"]]
    shape.op(ref, 18, 49, row["type_id"])
    item = n[ref["left"]]
    array = n[item["left"]]
    expect(item["kind"] == 22 and item["type_id"] == types[row["type_id"]]["element"] ==
           types[array["type_id"]]["element"] and printer.type(array["type_id"]) == "[..]Node#64",
           "expected a reference to a node row")
    edits.append((item, "kind", 21))
    shape.ref(n[item["right"]], node)
    column = n[array["left"]]
    shape.op(array, 18, 23, types[column["type_id"]]["element"])
    shape.field(column, p, 4, "nodes", 374, 16)
    shape.field(n[inst["right"]], f, 17, "coro_inst", 361, 65)

    expect(guard["kind"] == 27 and guard["third"] == -1, "wrong yield guard")
    edits.append((guard, "third", guard["right"]))
    low, high = shape.pair(n[guard["left"]], 53)
    signed, aux = shape.pair(low, 53)
    arg, zero = shape.pair(signed, 39)
    shape.ref(arg, inst)
    shape.op(zero, 12, 0, 5)
    field, small = shape.pair(aux, 39)
    shape.field(field, row, 13, "aux", 64, 60)
    shape.op(small, 12, 0, 4)
    other, length = shape.pair(high, 42)
    shape.field(other, row, 13, "aux", 64, 60)
    label = n[length["left"]]
    expect(label["symbol"] == length["symbol"] >= 0, "expected the built-in length")
    target = printer.symbols[label["symbol"]]
    expect(length["kind"] == 20 and length["type_id"] == 5 and label["kind"] == 17
           and printer.text(label) == printer.tokens[target["name_token"]]["text"] == "len"
           and target["scope"] == -2 and target["node"] == -1, "wrong yield count")
    table, = printer.chain(length["first"])
    data = n[table["left"]]
    address = n[data["left"]]
    shape.field(address, p, 75, "coro", 374, 370)
    shape.op(data, 18, 23, types[address["type_id"]]["element"])
    layout = types[data["type_id"]]
    yields = printer.chain(layout["first"])[2]
    expect(layout["kind"] == 8 and layout["size"] == 44 and yields["kind"] == 6
           and printer.text(yields) == "yields" and yields["integer"] == 8 and table["kind"] == 21
           and table["symbol"] == yields["id"] and table["type_id"] == yields["type_id"]
           and types[table["type_id"]]["kind"] == 5, "wrong coroutine yields")
    edits.extend([(high, "kind", 17), (length, "type_id", 4), (label, "symbol", -1),
                  (table, "symbol", -1), (yields, "integer", 7)])

    actions = shape.statements(n[guard["right"]])
    expect(len(actions) == 2, "expected a report followed by a return")
    call, stop = actions
    callee, (owner, body, index, message) = shape.call(call, "cg_body_fail", 0)
    expect(callee["id"] == reporter, "wrong yield reporter")
    shape.ref(owner, p)
    shape.ref(body, f)
    shape.ref(index, node)
    expect(message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"'
           and message["type_id"] == 12 and message["integer"] == 0, "wrong yield message")
    expect(stop["kind"] == 33 and stop["first"] == -1 and stop["symbol"] == fn["symbol"],
           "wrong coroutine yield return")
    edits.extend([(guard, "kind", 28),
                  (arg, "type_id", 4), (zero, "type_id", 4), (small, "type_id", 5),
                  (call, "next", -1), (call, "type_id", 1), (message, "kind", 12),
                  (message, "token", arg["token"]), (message, "integer", 1),
                  (stop, "symbol", -1), (stop, "first", arg["id"])])
    # Both reads of aux point into the same Node declaration.
    return list({(row["id"], key, wrong): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(printer, root, reporter):
    for row, key, wrong in source(printer, root, reporter):
        with altered(row, key, wrong):
            try:
                source(printer, root, reporter)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited coroutine yield at {row['id']}.{key}")


def sections(code, i, image):
    outer = pm.sequence(pm.parse(code))
    assert len(outer) == 65 and outer[62][0] == "W.Block"
    top = pm.sequence(outer[62][1][0])
    assert len(top) == 520 and top[42][0] == "W.Block"
    miss = pm.sequence(top[42][1][0])
    assert len(miss) == 19 and miss[17][0] == "W.Block"
    failure = pm.sequence(miss[17][1][0])
    assert len(failure) == 5 and failure[0][0] == "W.Block" and failure[4][0] == "W.Call"
    parallel = pm.sequence(failure[0][1][0])
    assert len(parallel) == 30
    parts = {"frame": outer[:62], "close": outer[63:], "node": top[:31], "load": top[31:42],
             "sign": miss[:3], "jump": miss[3:7],
             "args": miss[7:17], "parallel": parallel, "send": failure[1:4], "exit": miss[18:]}
    extra = f"""
def yield_code() -> W.Code:
  callee{i}()

def yield_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef yield_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, cg, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 127, 126]), b"") and entry["local_groups"] == [[21, "i32"], [9, "i64"]]
    # Keep both calls, including the later "unindexed yield" diagnostic.
    images = wasm.Static(set(), set(), views=set(), longest=160)
    body = linked(reader, {j: bodies[j] for j in (RESOLVER, cg)}, images=images)
    assert body.calls.count([cg, 3]) == 2 and body.code.count(f"callee{cg}()") == 2
    assert (86291, len(MESSAGE)) in images.views
    image = module.image(86291, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    return body.declaration(i) + sections(body.code, i, image), dict(entry, image=image)


def audit(proof, book, raw, entry):
    caller, target = entry["suspended"], entry["callers"][0]["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", target)}
    field = "Target_3a_yield__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticYield_3a_"
    used = reached(proof, [prefix + "split"])
    assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_yield__close",
            "Target_3a_yield__exit", prefix + "other", prefix + "invoke"} <= used
    used = reached(proof, [prefix + "trapped"])
    assert {prefix + k for k in ("split", "frame", "fetched", "budget")} <= used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticYieldLink_3a_" + law])
        assert {"DiagnosticYieldLink_3a_linked", "DiagnosticYieldLink_3a_receive",
                "DiagnosticFailure_3a_pop", "DiagnosticFailure_3a_through", "DiagnosticFailure_3a_passed",
                "DiagnosticCall_3a_passed", "Record_3a_recorded", "Wasm_3a_limited__in",
                "DiagnosticAvailable_3a_data", field} <= used
        assert {prefix + k for k in ("frame", "fetched", "read", "prepared", "tested", "missing",
                                     "copied", "serial", "sent", "forwarded", "reported", "delivered")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 224, 208), (98, 61, 60), (112, 193, 195), (158, 0, 2),
                         (166, 16, 20), (190, 20, 16), (212, 3, 26), (218, 90, 88),
                         (233, 3, 26), (236, 6, 5), (242, 2, 0), (250, 193, 195),
                         (254, 8, 4), (267, 26, 27), (271, 26, 27), (273, 0, 1),
                         (274, 83, 85), (278, 1, 0), (289, 60, 52), (306, 72, 74),
                         (311, 1, 0), (322, 60, 52), (347, 242, 241), (408, 89, 87),
                         (412, 0, 1), (414, 0, 2), (416, 16, 17), (418, 2, 0),
                         (420, 17, 16), (422, 3, 26), (424, 27, 28), (426, 147, 148),
                         (428, 133, 134), (430, 208, 224), (433, 28, 27), (437, 18, 17),
                         (443, 17, 16), (451, 225, 226), (469, 0, 1), (479, 226, 225),
                         (510, 1, 0), (513, 16, 17), (515, 27, 28), (517, 28, 27),
                         (519, 207, 225), (523, 1, 0), (7271, 5, 6)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited cg_coro_yield at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticYield_3a_"
    edits = []
    for step, part, op, old, new in (
            ("frame", "frame", "Small32", 96, 80),
            ("frame", "frame", "Small32", 37, 38),
            ("frame", "frame", "Small32", 77, 76),
            ("fetched", "node", "Get", 0, 2),
            ("fetched", "node", "Small32", 16, 20),
            ("fetched", "node", "Small32", 6, 5),
            ("fetched", "node", "Load32", 20, 16),
            ("fetched", "node", "Set", 15, 14),
            ("prepared", "load", "Get", 2, 0),
            ("prepared", "load", "Small32", 65, 67),
            ("prepared", "load", "Set", 26, 27),
            ("tested", "sign", "Get", 26, 3),
            ("tested", "sign", "Const64", 0, 1),
            ("copied", "args", "Get", 0, 1),
            ("copied", "args", "Get", 2, 0),
            ("copied", "args", "Get", 3, 1),
            ("copied", "args", "Set", 16, 17),
            ("copied", "args", "Set", 17, 16),
            ("copied", "args", "Set", 27, 28),
            ("copied", "args", "StaticView", 19, 20),
            ("copied", "args", "Set", 28, 27),
            ("copied", "args", "Set", 18, 17),
            ("serial", "parallel", "Small32", 97, 98),
            ("serial", "parallel", "BrIf", 0, 1),
            ("sent", "send", "Get", 16, 17),
            ("sent", "send", "Get", 27, 28),
            ("sent", "send", "Get", 28, 27)):
        edits.append((step, part, number(op, old), number(op, new)))
    edits.extend([("fetched", "node", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                  ("tested", "sign", ".Wasm_3a_LtS64", ".Wasm_3a_GtS64"),
                  ("missing", "jump", ".Wasm_3a_BrIf", ".Wasm_3a_Br")])
    baseline(prefix + "delivered")
    for step, part, old, new in edits:
        piece = "Target_3a_yield__" + part
        assert proof[piece].count(old) == 1, (step, piece)
        reject(prefix + step, piece, proof[piece].replace(old, new), part)
