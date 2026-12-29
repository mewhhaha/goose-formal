"""Bind the reporting arm hidden by parse_error's stopped projection."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
import proof_machine as pm
from trusted import capture, kernel, syntax


def source(printer, root, fatal, diagnose):
    # The source projection treats the call of diagnose as an abort.
    # Check every argument of that call separately, including the receiver
    # of the signed cursor read. The inlined helper remains in the capture.
    nodes, chain, symbols = printer.nodes, printer.chain, printer.symbols
    fn = nodes[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "parse_error", "wrong parser")
    params = chain(fn["first"])
    expect([printer.text(p) for p in params] == ["p", "c", "message"]
           and [printer.type(p["type_id"]) for p in params] == ["&Program", "&ParseCursor", "[]u8#1"],
           "wrong parser parameters")
    program, cursor, message = params
    layout = printer.types[printer.types[cursor["type_id"]]["element"]]
    fields = chain(layout["first"])
    expect(layout["size"] == 86, "wrong parser cursor size")

    def parameter(use, arg):
        expect(use["kind"] == 17 and use["symbol"] == arg["symbol"] and use["type_id"] == arg["type_id"]
               and symbols[arg["symbol"]]["node"] == arg["id"], "wrong argument")

    def field(expr, slot, name, offset, ty):
        decl = fields[slot]
        expect(expr["kind"] == 21 and expr["symbol"] == decl["id"] and printer.text(decl) == name
               and decl["integer"] == offset and expr["type_id"] == decl["type_id"] == ty, "wrong cursor field")
        ref = nodes[expr["left"]]
        expect(ref["kind"] == 18 and ref["integer"] == 23 and ref["type_id"] == layout["id"], "wrong receiver")
        use = nodes[ref["left"]]
        parameter(use, cursor)
        return decl, use

    def call(expr, name, target, result):
        callee = nodes[expr["left"]]
        expect(expr["kind"] == 20 and expr["type_id"] == result and callee["kind"] == 17
               and printer.text(callee) == name and expr["symbol"] == callee["symbol"] == nodes[target]["symbol"]
               and symbols[expr["symbol"]]["node"] == target, "wrong parser callee")
        return chain(expr["first"])

    block = nodes[fn["right"]]
    write, done = chain(block["first"])
    expect(block["kind"] == 11 and write["kind"] == 36 and write["integer"] == 36 and write["type_id"] == 0,
           "expected failure write")
    flag, yes = nodes[write["left"]], nodes[write["right"]]
    failed, a = field(flag, 17, "failed", 73, 1)
    expect(yes["kind"] == 15 and yes["integer"] == yes["type_id"] == 1 and printer.text(yes) == "true",
           "expected true")
    expect(done["kind"] == 33 and done["symbol"] == fn["symbol"], "expected tail return")
    branch, = chain(done["first"])
    then = nodes[branch["right"]]
    expect(branch["kind"] == 27 and branch["third"] == -1 and then["kind"] == 11, "expected reporting arm")
    guard = nodes[branch["left"]]
    expect(guard["kind"] == 19 and guard["integer"] == 52 and guard["type_id"] == 1, "wrong conjunction")
    first, second = nodes[guard["left"]], nodes[guard["right"]]
    expect(all(op["kind"] == 18 and op["integer"] == 47 and op["type_id"] == 1 for op in (first, second)),
           "expected two negations")
    test = nodes[first["left"]]
    tentative, b = field(test, 16, "tentative", 72, 1)
    active = nodes[second["left"]]
    arg, = call(active, "parse_at_fatal_eof", fatal, 1)
    parameter(arg, cursor)
    send, = chain(then["first"])
    receiver, index, text = call(send, "diagnose", diagnose, 0)
    parameter(receiver, program)
    at, c = field(index, 1, "at", 8, 5)
    parameter(text, message)
    return [(write, "integer", 26), (flag, "symbol", tentative["id"]), (failed, "integer", 72),
            (a, "symbol", program["symbol"]), (yes, "integer", 0), (done, "symbol", -1),
            (branch, "third", then["id"]), (guard, "integer", 53), (first, "integer", 23),
            (second, "integer", 23), (test, "symbol", failed["id"]), (tentative, "integer", 73),
            (b, "symbol", program["symbol"]), (active, "symbol", send["symbol"]),
            (arg, "symbol", program["symbol"]), (send, "symbol", active["symbol"]),
            (receiver, "symbol", cursor["symbol"]), (index, "symbol", fields[2]["id"]),
            (at, "integer", 16), (c, "symbol", program["symbol"]), (text, "symbol", cursor["symbol"])]


def origin(ir, printer, root, fatal, diagnose):
    changes = source(printer, root, fatal, diagnose)
    for row, key, wrong in changes:
        with altered(row, key, wrong):
            try:
                source(printer, root, fatal, diagnose)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited parse_error at {row['id']}.{key}")
    cap = capture.capture_root(ir, root)
    syntax.check_syntax(cap.evidence, cap.checked_rows, syntax.collect(cap.checked_rows, ir["sources"]))
    assert cap.evidence["function"] == "parse_error" and cap.evidence["stops"] == ["diagnose"]
    kernel.audit_stops(cap.evidence, cap.modules()["Capture.bend"], True)
    assert cap.written == 1 and cap.record_positions == [0, 1] and cap.projected["observed"] == []
    record, = cap.projected["others"]
    assert [(f["ordinal"], f["name"], f["offset"]) for f in record["observed"]] == [
        (1, "at", 8), (2, "end", 16), (3, "tokens", 24), (16, "tentative", 72), (17, "failed", 73)]
    table = record["observed"][2]["table"]
    assert (table["mode"], table["stride"]) == ("slice", 32)
    assert table["columns"] == [dict(name="kind", ordinal=7, offset=30, type=6),
                                dict(name="flags", ordinal=8, offset=31, type=6)]
    return cap


def quoted(module, i, diagnose, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126]), b"") and entry["local_groups"] == [[3, "i32"], [2, "i64"]]
    body = linked(reader, bodies)
    assert body.calls.count([diagnose, 3]) == 1
    outer, = pm.sequence(pm.parse(body.code))
    assert outer[0] == "W.Block"
    top = pm.sequence(outer[1][0])
    assert len(top) == 17 and top[-2][0] == "W.Block"
    mid = pm.sequence(top[-2][1][0])
    assert len(mid) == 29 and mid[13][0] == "W.Block" and mid[-1][0] == "W.Call"
    parts = {"mark": top[:-2], "tentative": mid[:11], "fatal": mid[11:14],
             "stop": mid[14:16], "forward": mid[16:-1], "return": top[-1:]}
    extra = f"""
{body.declaration(i)}

def parser() -> W.Code:
  callee{i}()
"""
    for part, steps in parts.items():
        code = pm.body(steps, "W.End{}").replace("Target.", "")
        extra += f"\ndef parser_{part}() -> W.Code:\n  {code}\n"
    bodies[i] = 3, body
    return extra, entry


def audit(proof, book, raw, cap, entry):
    # The parser and its inlined helper are a second capture. Translate
    # only the module name, including the tree's reference to body1.
    prefix = "ParserSource_3a_"
    terms = {k: v for k, v in proof.items() if k.startswith(prefix)}
    assert terms.keys() == {prefix + k for k in ("body1", "tree", "inputs")}
    quoted = "\n" + "\n\n".join(terms.values()).replace(prefix, "Capture_3a_") + "\n"
    signature = {name: getattr(cap, name)
                 for name in ("parameters", "results", "memory", "reference", "globals", "writer", "projected",
                              "report", "emission")}
    signature["written"] = cap.record_positions[cap.written]
    kernel.audit_tree(quoted, cap.modules()["Capture.bend"], cap.evidence["functions"])
    kernel.audit_inputs(quoted, signature, cap.evidence, "parse_error", None)
    caller, target = entry["parser_caller"], entry["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", target)}
    assert {f"Target_3a_callee{i}", "CallerTarget_3a_code", "Target_3a_code", "Target_3a_diagnose"
            } <= reached(proof, ["DiagnosticParserLink_3a_split"])
    common = {"DiagnosticParser_3a_" + k for k in (
        "agreed", "source__decision", "received", "marked", "tested", "checked",
        "untouched", "seen", "twice", "skipped")}
    assert common | terms.keys() <= reached(proof, ["DiagnosticParser_3a_projected"])
    assert {"DiagnosticParser_3a_" + k for k in (
        "started", "marked", "tested", "checked", "trapped")
    } <= reached(proof, ["DiagnosticParser_3a_denied"])
    for law, tag in (("recorded", "DiagnosticMessage"), ("quiet", "DiagnosticSites"),
                     ("formatted", "DiagnosticFirstNote"), ("repeated", "DiagnosticRevisit")):
        required = {"DiagnosticParserLink_3a_connected", "DiagnosticParser_3a_passed",
                    "DiagnosticCall_3a_passed", tag + "_3a_recorded", "Record_3a_recorded"}
        assert common | required <= reached(proof, ["DiagnosticParserLink_3a_" + law])
    start = caller["instruction_offset"]
    for at, old, new in ((11, 0xc9, 0xc8), (22, 1, 0), (48, 0xc8, 0xc9), (65, 0, 1),
                         (81, 8, 16), (105, 16, 8), (120, 0x53, 0x54), (132, 24, 16),
                         (180, 0x5a, 0x56), (206, 30, 31), (224, 0x51, 0x52), (314, 31, 30),
                         (330, 1, 2), (338, 0x47, 0x46), (351, 0, 1), (353, 0, 1),
                         (363, 8, 16), (379, 2, 6), (381, 0x86, 0x88), (385, 0, 1)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited parse_error at {at}")


def reject_steps(proof, baseline, reject):
    def edit(law, piece, old, new):
        goal = "DiagnosticParser_3a_" + law
        baseline(goal)
        assert proof[piece].count(old) == 1
        reject(goal, piece, proof[piece].replace(old, new), law)

    edit("source", "ParserSource_3a_tree", "(.True, ())", "(.False, ())")
    edit("source", "ParserSource_3a_body1", ".Semantics_3a_SignedLt", ".Semantics_3a_SignedGt")
    for law, code, op, old, new in (
            ("marked", "mark", "Small32", 73, 72),
            ("tested", "tentative", "Small32", 72, 73),
            ("checked", "fatal", "Small32", 30, 31),
            ("checked", "fatal", "Small32", 31, 30),
            ("untouched", "forward", "Get", 2, 6),
            ("twice", "stop", "Get", 3, 5),
            ("skipped", "return", "Br", 0, 1)):
        head = f"(.Wasm_3a_{op}, ("
        edit(law, "Target_3a_parser__" + code, head + kernel.nat(old) + ",", head + kernel.nat(new) + ",")
    # The body also has two 8-byte load bounds. Change only the
    # position offset before the add.
    def position(offset):
        return "(.Wasm_3a_Small32, (" + kernel.nat(offset) + ", ())), ((.Wasm_3a_Step, ((.Wasm_3a_Add32,"
    edit("seen", "Target_3a_parser__forward", position(8), position(16))
    edit("checked", "Target_3a_parser__fatal", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64")
