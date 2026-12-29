"""Check the rejection and split-token arms of parse_angle_end."""
from diagnostic_call import RESOLVER, altered, expect
from changes import reached
import proof_machine as pm
from trusted import capture, kernel, syntax, wasm

MESSAGE = "expected > to close type argument list"


def source(printer, root, accept, kind, parse):
    nodes, chain, symbols = printer.nodes, printer.chain, printer.symbols
    fn = nodes[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "parse_angle_end", "wrong angle closer")
    program, cursor = chain(fn["first"])
    expect(printer.type(program["type_id"]) == "&Program" and printer.type(cursor["type_id"]) == "&ParseCursor",
           "wrong angle parameters")
    layout = printer.types[printer.types[cursor["type_id"]]["element"]]
    fields = chain(layout["first"])
    expect(layout["size"] == 86, "wrong cursor width")

    def parameter(use, arg):
        expect(use["kind"] == 17 and use["symbol"] == arg["symbol"] and use["type_id"] == arg["type_id"]
               and symbols[arg["symbol"]]["node"] == arg["id"], "wrong angle argument")

    def call(expr, target, result):
        callee = nodes[expr["left"]]
        expect(expr["kind"] == 20 and expr["type_id"] == result and callee["kind"] == 17
               and expr["symbol"] == callee["symbol"] == nodes[target]["symbol"]
               and symbols[expr["symbol"]]["node"] == target and nodes[target]["kind"] == 3
               and printer.text(callee) == printer.text(nodes[target]), "wrong angle call")
        return chain(expr["first"])

    def const(use, name, value):
        sym = symbols[use["symbol"]]
        expect(sym["owner"] == -1 and sym["flags"] == 2, "wrong constant binding")
        decl = nodes[sym["node"]]
        rhs = nodes[decl["right"]]
        expect(use["kind"] == 17 and decl["kind"] == 10 and use["type_id"] == decl["type_id"] == 5
               and decl["symbol"] == use["symbol"] and decl["token"] == sym["name_token"]
               and printer.text(decl) == printer.text(use) == name and decl["flags"] == 256
               and rhs["kind"] == 12 and rhs["type_id"] == 5 and rhs["integer"] == value
               and printer.text(rhs) == str(value), "wrong delimiter constant")
        return rhs

    def branch(stmt):
        yes = nodes[stmt["right"]]
        expect(stmt["kind"] == 27 and stmt["third"] == -1 and yes["kind"] == 11, "wrong angle branch")
        return nodes[stmt["left"]], chain(yes["first"])

    def returned(ret, caller):
        expect(ret["kind"] == 33 and ret["symbol"] == nodes[caller]["symbol"], "wrong return")
        return chain(ret["first"])

    block = nodes[fn["right"]]
    expect(block["kind"] == 11, "expected angle-end body")
    first, second, send = chain(block["first"])
    test, (done,) = branch(first)
    a, gt = call(test, accept, 1)
    parameter(a, cursor)
    greater = const(gt, "T_GT", 40)
    expect(not returned(done, root), "wrong accepted return")
    # Only the early return in parse_accept is reachable on this domain.
    arg, want = chain(nodes[accept]["first"])
    body = nodes[nodes[accept]["right"]]
    expect(body["kind"] == 11 and arg["type_id"] == cursor["type_id"] and want["type_id"] == 5,
           "expected parse_accept on the same cursor layout")
    prefix, *_ = chain(body["first"])
    mismatch, (early,) = branch(prefix)
    expect(mismatch["kind"] == 19 and mismatch["integer"] == 38 and mismatch["type_id"] == 1
           and mismatch["aux"] == 5, "wrong acceptance test")
    actual, = call(nodes[mismatch["left"]], kind, 5)
    parameter(actual, arg)
    parameter(nodes[mismatch["right"]], want)
    no, = returned(early, accept)
    expect(no["kind"] == 15 and no["type_id"] == 1 and no["integer"] == 0 and printer.text(no) == "false",
           "expected false")
    split, (store, finish) = branch(second)
    expect(split["kind"] == 19 and split["integer"] == 37 and split["type_id"] == 1
           and split["aux"] == 5, "wrong split test")
    b, = call(nodes[split["left"]], kind, 5)
    parameter(b, cursor)
    shifted = const(nodes[split["right"]], "T_SHR", 44)
    expect(store["kind"] == 36 and store["integer"] == 36, "expected half-angle write")
    flag, yes = nodes[store["left"]], nodes[store["right"]]
    ref, field = nodes[flag["left"]], fields[9]
    expect(flag["kind"] == 21 and flag["symbol"] == field["id"] and printer.text(field) == "half_angle"
           and field["integer"] == 37 and flag["type_id"] == field["type_id"] == 1
           and ref["kind"] == 18 and ref["integer"] == 23 and ref["type_id"] == layout["id"],
           "wrong half-angle field")
    dest = nodes[ref["left"]]
    parameter(dest, cursor)
    expect(yes["kind"] == 15 and yes["integer"] == yes["type_id"] == 1 and printer.text(yes) == "true",
           "expected true")
    expect(not returned(finish, root), "wrong split-token return")
    p, at, msg = call(send, parse, 0)
    parameter(p, program)
    parameter(at, cursor)
    expect(msg["kind"] == 14 and printer.type(msg["type_id"]) == "[]u8#1" and printer.text(msg) == '"' + MESSAGE + '"',
           "wrong literal")
    return [(block, "kind", 27), (first, "third", done["id"]), (test, "symbol", send["symbol"]), (a, "symbol", p["symbol"]),
            (greater, "integer", 44), (done, "first", a["id"]), (prefix, "third", done["id"]),
            (mismatch, "integer", 37), (actual, "symbol", cursor["symbol"]), (no, "integer", 1),
            (second, "third", done["id"]), (split, "integer", 38), (b, "symbol", p["symbol"]),
            (mismatch, "aux", 6), (split, "aux", 6), (symbols[gt["symbol"]], "flags", 0),
            (shifted, "integer", 40), (store, "integer", 26), (field, "integer", 32),
            (dest, "symbol", p["symbol"]), (yes, "integer", 0), (finish, "symbol", -1),
            (send, "symbol", test["symbol"]), (p, "symbol", at["symbol"]), (at, "symbol", p["symbol"]),
            (msg, "token", yes["token"])]


def origin(ir, printer, root, accept, kind, parse):
    for row, key, wrong in source(printer, root, accept, kind, parse):
        with altered(row, key, wrong):
            try:
                source(printer, root, accept, kind, parse)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited parse_angle_end at {row['id']}.{key}")
    cap = capture.capture_root(ir, kind)
    syntax.check_syntax(cap.evidence, cap.checked_rows, syntax.collect(cap.checked_rows, ir["sources"]))
    assert cap.evidence["function"] == "parse_kind"
    assert [(f["ordinal"], f["name"], f["offset"]) for f in cap.projected["observed"]] == [
        (4, "kind", 32), (9, "half_angle", 37)]
    return cap


def quoted(module, i, parse, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127]), b"") and entry["local_groups"] == [[5, "i32"], [6, "i64"]]
    images = wasm.Static(set(), set(), views=set())
    body = linked(reader, bodies, images=images)
    assert body.calls.count([parse, 3]) == 1 and images.views == {(36680, len(MESSAGE))}
    image = module.image(*next(iter(images.views)))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    def block(pair, count):
        tag, args = pair
        assert tag == "W.Block"
        code = pm.sequence(args[0])
        assert len(code) == count
        return code

    outer, = pm.sequence(pm.parse(body.code))
    top = block(outer, 6)
    assert top[-1][0] == "W.Call"
    first = block(top[0], 9)
    accept = block(first[4], 7)
    miss = block(accept[0], 10)
    second = block(top[1], 23)
    pieces = {"bind": first[:4], "compare": miss, "accept": accept[1:], "decision": first[5:],
              "split": second[:7], "store": second[7:], "arguments": top[2:-1]}
    extra = f"""
{body.declaration(i)}

def angle_code() -> W.Code:
  callee{i}()

def angle_target() -> W.Immediate:
  {wasm.groups(parse)}

def angle_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, steps in pieces.items():
        code = pm.body(steps, "W.End{}").replace("Target.", "")
        extra += f"\ndef angle_{part}() -> W.Code:\n  {code}\n"
    return extra, dict(entry, image=image)


def audit(proof, book, raw, entry):
    caller = entry["angle"]
    index = caller["function_index"]
    parse = entry["parser_caller"]["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, index, functions)
    assert functions[index][1] == {("callee", RESOLVER), ("callee", parse)}
    split = reached(proof, ["DiagnosticAngle_3a_split"])
    assert {f"Target_3a_callee{index}", f"Target_3a_callee{parse}", "Target_3a_parser",
            "Target_3a_angle__target", "Target_3a_angle__accept"} <= split
    assert "DiagnosticAngle_3a_captured" in proof
    field = "Target_3a_angle__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    common = {"DiagnosticAngle_3a_" + k for k in ("compared", "skipped", "ready", "reread", "chosen")}
    common.update({"KindSource_3a_inputs", "KindSource_3a_tree", "Target_3a_angle__accept"})
    assert common | {"DiagnosticAngle_3a_wrote"} <= reached(proof, ["DiagnosticAngle_3a_shifted"])
    common.update({field, "DiagnosticAngle_3a_passed", "DiagnosticAngle_3a_packed", "DiagnosticAngleLink_3a_supplied"})
    assert common | {"DiagnosticParser_3a_agreed"} <= reached(proof, ["DiagnosticAngleLink_3a_reported"])
    for law in ("recorded", "quiet", "formatted", "repeated"):
        required = {"DiagnosticParserLink_3a_" + law, "DiagnosticCall_3a_passed", "Record_3a_recorded"}
        assert common | required <= reached(proof, ["DiagnosticAngleLink_3a_" + law])
    start = caller["instruction_offset"]
    for at, old, new in ((5, 1, 0), (9, 40, 44), (32, 37, 32), (66, 32, 33),
                         (90, 40, 44), (91, 0x51, 0x52), (95, 0, 1), (99, 1, 0),
                         (1018, 1, 0), (1025, 2, 3), (1028, 0, 1), (1051, 37, 32), (1085, 32, 37),
                         (1109, 44, 40), (1110, 0x52, 0x51), (1122, 37, 32), (1132, 1, 0),
                         (1148, 1, 0), (1151, 0, 1), (1153, 1, 0), (1155, 0xc8, 0xc9),
                         (1159, 0xe0, 0xd0), (1162, 0xce, 0xcf)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, index)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited parse_angle_end at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    changes = [("captured", "KindSource_3a_tree", "(.Goose_3a_Member, (" + kernel.nat(0) + ", (" + kernel.nat(4),
                "(.Goose_3a_Member, (" + kernel.nat(0) + ", (" + kernel.nat(9))]
    for law, part, op, old, new in (
            ("compared", "compare", "Small32", 37, 32),
            ("skipped", "decision", "BrIf", 0, 1),
            ("reread", "split", "Small32", 32, 37),
            ("reread", "split", "Const64", 44, 40),
            ("wrote", "store", "Small32", 37, 32),
            ("wrote", "store", "Br", 1, 0),
            ("packed", "arguments", "Get", 1, 0),
            ("packed", "arguments", "StaticView", 72, 73)):
        changes.append((law, "Target_3a_angle__" + part, number(op, old), number(op, new)))
    changes.append(("compared", "Target_3a_angle__compare", ".Wasm_3a_Eq64", ".Wasm_3a_Ne64"))
    prefix = "DiagnosticAngle_3a_"
    baseline(*(prefix + law for law in sorted({law for law, *_ in changes})))
    for law, piece, old, new in changes:
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
