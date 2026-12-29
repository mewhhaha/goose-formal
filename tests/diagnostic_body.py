"""Both branches of cg_body_fail, including its previously stopped call."""

from changes import reached
from diagnostic_call import RESOLVER, altered, expect
import diagnostic_failure as fail
import proof_machine as pm
from trusted import capture, kernel, syntax, wasm


def source(printer, root, cg):
    """The call's arguments are omitted from the parallel-only projection."""
    nodes, chain = printer.nodes, printer.chain
    fn = nodes[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "cg_body_fail", "expected body reporter")
    params = chain(fn["first"])
    expect([printer.text(p) for p in params] == ["p", "f", "node", "message"]
           and [printer.type(p["type_id"]) for p in params] == ["&Program", "&CgBody", "i64", "[]u8#1"],
           "wrong body arguments")
    p, f, node, text = params
    body = printer.types[printer.types[f["type_id"]]["element"]]
    fields = chain(body["first"])
    expect(body["size"] == 361, "changed CgBody layout")

    def parameter(use, arg):
        expect(use["kind"] == 17 and use["symbol"] == arg["symbol"] and use["type_id"] == arg["type_id"]
               and printer.symbols[arg["symbol"]]["node"] == arg["id"], "wrong argument")

    def flag(expr, slot, name, at):
        ref = nodes[expr["left"]]
        decl = fields[slot]
        expect(expr["kind"] == 21 and expr["symbol"] == decl["id"] and printer.text(decl) == name
               and decl["integer"] == at and expr["type_id"] == decl["type_id"] == 1, "wrong flag")
        expect(ref["kind"] == 18 and ref["integer"] == 23 and ref["type_id"] == body["id"], "wrong receiver")
        parameter(nodes[ref["left"]], f)
        return decl, nodes[ref["left"]]

    top = nodes[fn["right"]]
    branch, send = chain(top["first"])
    block = nodes[branch["right"]]
    expect(top["kind"] == block["kind"] == 11 and branch["kind"] == 27 and branch["third"] == -1,
           "expected one branch")
    write, done = chain(block["first"])
    expect(write["kind"] == 36 and write["integer"] == 36 and write["type_id"] == 0, "expected assignment")
    guard, target, yes = (nodes[i] for i in [branch["left"], write["left"], write["right"]])
    parallel, a = flag(guard, 21, "parallel", 97)
    failed, b = flag(target, 22, "failed", 98)
    expect(yes["kind"] == 15 and yes["integer"] == 1 and yes["type_id"] == 1
           and printer.text(yes) == "true", "expected true")
    expect(done["kind"] == 33 and done["symbol"] == fn["symbol"] and done["first"] == -1, "expected return")
    name = nodes[send["left"]]
    expect(send["kind"] == 20 and send["type_id"] == 0 and name["kind"] == 17 and printer.text(name) == "cg_fail"
           and name["symbol"] == send["symbol"] == nodes[cg]["symbol"] and printer.symbols[send["symbol"]]["node"] == cg,
           "changed body reporter")
    owner, index, msg = chain(send["first"])
    for use, arg in zip([owner, index, msg], [p, node, text]):
        parameter(use, arg)
    return [(guard, "symbol", failed["id"]), (target, "symbol", parallel["id"]), (parallel, "integer", 96),
            (failed, "integer", 97), (a, "symbol", p["symbol"]), (b, "symbol", p["symbol"]),
            (yes, "integer", 0), (done, "first", guard["id"]), (write, "integer", 26),
            (branch, "third", block["id"]), (send, "symbol", fn["symbol"]), (owner, "symbol", f["symbol"]),
            (index, "symbol", text["symbol"]), (msg, "symbol", node["symbol"])]


def origin(ir, printer, root, cg):
    changes = source(printer, root, cg)
    for row, key, value in changes:
        with altered(row, key, value):
            try:
                source(printer, root, cg)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited cg_body_fail at {row['id']}.{key}")
    cap = capture.capture_root(ir, root)
    syntax.check_syntax(cap.evidence, cap.checked_rows, syntax.collect(cap.checked_rows, ir["sources"]))
    assert cap.evidence["function"] == "cg_body_fail" and cap.evidence["stops"] == ["cg_fail"]
    kernel.audit_stops(cap.evidence, cap.modules()["Capture.bend"], True)
    return cap


def quoted(module, i, cg, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126]), b"") and entry["local_groups"] == [[2, "i32"]]
    body = linked(reader, bodies)
    assert body.calls.count([cg, 3]) == 1
    outer, = pm.sequence(pm.parse(body.code))
    choice, *send = pm.sequence(outer[1][0])
    assert choice[0] == outer[0] == "W.Block" and len(send) == 4 and send[-1][0] == "W.Call"
    return f"""
{body.declaration(i)}

def body_failure() -> W.Code:
  callee{i}()

def cg() -> W.Immediate:
  {wasm.groups(cg)}

def body_choice() -> W.Code:
  {pm.show(choice[1][0]).replace("Target.", "")}

def body_send() -> W.Code:
  {pm.body(send[:-1], "W.End{}").replace("Target.", "")}
""", entry


def audit(proof, book, raw, cap, entry):
    fail.check_captures(proof, [cap], "BodySource_3a_")
    caller = entry["body_caller"]
    index = caller["function_index"]
    cg = entry["callers"][0]["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, index, functions)
    assert functions[index][1] == {("callee", RESOLVER), ("callee", cg)}
    split = reached(proof, ["DiagnosticBody_3a_split"])
    assert {f"Target_3a_callee{index}", f"Target_3a_callee{cg}"} <= split
    assert {"DiagnosticBody_3a_parallel", "BodySource_3a_tree", "BodySource_3a_inputs"} <= reached(
        proof, ["DiagnosticBody_3a_returned"])
    for path in ("entered", "recorded", "quiet", "formatted"):
        assert {"DiagnosticBody_3a_passed", "DiagnosticFailure_3a_" + path} <= reached(
            proof, ["DiagnosticBody_3a_" + path])
    start = caller["instruction_offset"]
    for at, old, new in ((5, 1, 0), (13, 0xe1, 0xe2), (31, 0, 1), (41, 0xe2, 0xe1),
                         (52, 1, 0), (68, 1, 0), (71, 0, 1), (73, 2, 3), (75, 3, 2), (77, 0xcf, 0xd0)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, index)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited cg_body_fail at {at}")


def reject_steps(proof, baseline, reject):
    def operand(op, i):
        return f"(.Wasm_3a_{op}, ({kernel.nat(i)},"

    for law, edits in (
        ("parallel", (("choice", "Small32", 98, 97),)),
        ("passed", (("choice", "Small32", 97, 98), ("send", "Get", 2, 3))),
    ):
        goal = "DiagnosticBody_3a_" + law
        baseline(goal)
        for section, op, old, new in edits:
            piece = "Target_3a_body__" + section
            before, after = operand(op, old), operand(op, new)
            assert proof[piece].count(before) == 1
            reject(goal, piece, proof[piece].replace(before, after), f"{op} {old} -> {new}")

    goal, piece = "DiagnosticBody_3a_returned", "BodySource_3a_tree"
    baseline(goal)
    assert proof[piece].count("(.True, ())") == 1
    reject(goal, piece, proof[piece].replace("(.True, ())", "(.False, ())"), "cleared failure flag")
