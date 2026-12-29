"""Check parse_ns_error's caller shape outside the one-record projection."""
from diagnostic_call import RESOLVER, altered, expect
from changes import reached
import proof_machine as pm
import record_diagnostic as record
from trusted import kernel, wasm
from trusted.layout import Reader, layout


def source(printer, root, token, parse):
    nodes, types = printer.nodes, printer.types
    fn = nodes[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "parse_ns_error", "wrong namespace reporter")
    params = printer.chain(fn["first"])
    expect([printer.text(p) for p in params] == ["p", "c", "prefix", "tok", "suffix"]
           and [printer.type(p["type_id"]) for p in params] ==
           ["&Program", "&ParseCursor", "[]u8#1", "i64", "[]u8#1"], "wrong namespace arguments")
    program, cursor, left, index, right = params
    block = nodes[fn["right"]]
    decl, first, second, third, send = printer.chain(block["first"])
    array = types[decl["type_id"]]
    empty = nodes[decl["right"]]
    expect(block["kind"] == 11 and decl["kind"] == 10 and array["size"] == 24
           and printer.type(array["id"]) == "[..]u8#1" and empty["kind"] == 24
           and empty["type_id"] == array["id"] and empty["first"] == -1, "wrong local message")

    def same(use, arg):
        expect(use["kind"] == 17 and use["symbol"] == arg["symbol"] and use["type_id"] == arg["type_id"]
               and printer.symbols[arg["symbol"]]["node"] == arg["id"], "wrong message operand")

    def call(expr, name, target, result=0):
        callee = nodes[expr["left"]]
        ref = printer.symbols[expr["symbol"]]
        expect(expr["kind"] == 20 and expr["type_id"] == result and callee["kind"] == 17
               and printer.text(callee) == name and expr["symbol"] == callee["symbol"]
               and ref["node"] == target and printer.tokens[ref["name_token"]]["text"] == name,
               "wrong namespace callee")
        return printer.chain(expr["first"])

    (a, prefix), (b, text), (c, suffix) = [call(stmt, "append", -1) for stmt in (first, second, third)]
    for dest in (a, b, c):
        same(dest, decl)
    same(prefix, left)
    same(suffix, right)
    expect(printer.type(text["type_id"]) == "[]u8#1", "wrong spelling view")
    owner, tok = call(text, "token_text", token, text["type_id"])
    same(owner, program)
    same(tok, index)
    p, at, msg = call(send, "parse_error", parse)
    same(p, program)
    same(at, cursor)
    same(msg, decl)
    return [(decl, "kind", 17), (empty, "first", prefix["id"]), (array, "element", 5),
            (first, "symbol", send["symbol"]), (second, "symbol", send["symbol"]),
            (third, "symbol", send["symbol"]), (a, "symbol", left["symbol"]),
            (b, "symbol", right["symbol"]), (c, "symbol", left["symbol"]),
            (prefix, "symbol", right["symbol"]), (suffix, "symbol", left["symbol"]),
            (text, "symbol", send["symbol"]), (owner, "symbol", cursor["symbol"]),
            (tok, "symbol", cursor["symbol"]), (send, "symbol", text["symbol"]),
            (p, "symbol", cursor["symbol"]), (at, "symbol", program["symbol"]),
            (msg, "symbol", left["symbol"])]


def origin(printer, root, token, parse):
    for row, key, wrong in source(printer, root, token, parse):
        with altered(row, key, wrong):
            try:
                source(printer, root, token, parse)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited parse_ns_error at {row['id']}.{key}")


def quoted(module, i, parse, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126, 126]), b"") and entry["local_groups"] == [[4, "i64"], [10, "i32"]]
    # A zero-byte copy still needs a source within linear memory.
    limit = module.page_limits()["initial"] * 65536
    images = wasm.Static(set(), set(), True, empty_limit=limit)
    body = linked(reader, bodies, local_text=True, images=images)
    assert body.code.count("W.EmptyView{") == 1
    assert body.calls.count([parse, 3]) == 1
    top = pm.sequence(pm.parse(body.code))
    assert len(top) == 29 and top[24][0] == "W.Block"
    inner = pm.sequence(top[24][1][0])
    assert len(inner) == 60 and inner[32][0] == "W.Block" and inner[57][0] == "W.Call"
    inline = pm.sequence(inner[32][1][0])
    assert len(inline) == 99 and inline[0][0] == "W.Block"
    guard = pm.sequence(inline[0][1][0])
    assert len(guard) == 13 and guard[3][0] == "W.If32"
    pieces = {"alloc": top[:24], "init": inner[:20], "prepare": inner[20:32],
              "sign": guard[:3], "past": guard[3:4], "empty": guard[4:],
              "row": inline[1:32], "text": inline[32:71], "span": inline[71:81],
              "pack": inline[81:], "add": inner[33:38], "suffix": inner[38:48],
              "args": inner[48:57], "leave": inner[58:], "restore": top[25:]}
    extra = f"""
{body.declaration(i)}

def ns_code() -> W.Code:
  callee{i}()

def ns_target() -> W.Immediate:
  {wasm.groups(parse)}
"""
    for part, steps in pieces.items():
        code = pm.body(steps, "W.End{}").replace("Target.", "")
        extra += f"\ndef ns_{part}() -> W.Code:\n  {code}\n"
    return extra, entry


def audit(proof, book, raw, entry):
    caller = entry["namespace"]
    index = caller["function_index"]
    parse = entry["parser_caller"]["function_index"]
    functions = {}
    limit = layout(raw).page_limits()["initial"] * 65536
    kernel.audit_encoding(book, raw, caller, index, functions, empty_limit=limit)
    assert functions[index][1] == {("callee", RESOLVER), ("callee", record.FORWARD), ("callee", parse)}
    split = reached(proof, ["DiagnosticNamespaceLink_3a_split"])
    assert {f"Target_3a_callee{index}", f"Target_3a_callee{parse}", "Target_3a_parser",
            "Target_3a_ns__target"} <= split
    assert "DiagnosticMissing_3a_restored" in reached(proof, ["DiagnosticNamespaceLink_3a_exits"])
    assert {"DiagnosticNamespace_3a_read", "DiagnosticNamespace_3a_checked", "DiagnosticNamespace_3a_origin",
            "DiagnosticMissing_3a_faulty", "DiagnosticMissing_3a_invalid", "DiagnosticMissing_3a_outside"} <= reached(
        proof, ["DiagnosticMissing_3a_denied"])
    common = {"DiagnosticNamespace_3a_" + k for k in (
        "origin", "captured", "agrees", "joined", "allocated", "appended", "prepared", "signed",
        "tested", "inside", "loaded", "checked", "formed", "added", "suffixed", "forwarded", "passed")}
    common.update("DiagnosticMissing_3a_" + k for k in (
        "valid", "early", "escaped", "rejected", "jumped", "skipped", "agrees", "added", "joined",
        "copied", "suffixed", "forwarded", "fallback", "named", "selected", "passed"))
    common.update({"TokenSource_3a_inputs", "TokenSource_3a_tree", "DiagnosticNamespaceLink_3a_current",
                   "DiagnosticNamespaceLink_3a_supplied"})
    assert common | {"DiagnosticParser_3a_agreed"} <= reached(proof, ["DiagnosticNamespaceLink_3a_reported"])
    for law in ("recorded", "quiet", "formatted", "repeated"):
        required = {"DiagnosticParserLink_3a_" + law, "DiagnosticCall_3a_passed", "Record_3a_recorded"}
        assert common | required <= reached(proof, ["DiagnosticNamespaceLink_3a_" + law])
    start = caller["instruction_offset"]
    # Use the actual 28160 immediate to test the first invalid address
    # at a tighter limit, both on input and on the exported term.
    assert raw[start + 742:start + 746] == bytes.fromhex("4280dc01")
    edge = 28160
    pointer = raw[start + 743:start + 746]
    assert wasm.instruction(Reader(pointer), 0x42,
                            wasm.Static(set(), set(), True, empty_limit=edge)) == "EmptyView{0n, 92n, 1n}"
    for check in (
        lambda: wasm.instruction(Reader(pointer), 0x42, wasm.Static(set(), set(), True, empty_limit=edge - 1)),
        lambda: kernel.audit_code(book, f"callee{index}", edge - 1),
    ):
        try:
            check()
        except ValueError as exc:
            assert "empty text source outside initial memory" in str(exc), exc
        else:
            raise AssertionError("accepted an empty copy from beyond initial memory")
    for at, old, new in ((5, 24, 16), (421, 2, 4), (651, 0, 1), (655, 3, 4), (674, 0x53, 0x54),
                         (737, 0x59, 0x55), (741, 0, 1), (743, 0x80, 0x81), (747, 5, 4),
                         (749, 15, 16), (753, 16, 15), (757, 1, 0),
                         (902, 8, 12), (928, 12, 8), (950, 0x56, 0x5a), (982, 0x7d, 0x7c),
                         (1229, 4, 2), (1450, 0, 1), (1452, 1, 0), (1464, 20, 16), (1472, 0, 8),
                         (1484, 0xce, 0xcf), (1487, 12, 11), (1492, 10, 11), (1496, 9, 10)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, index)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited parse_ns_error at {at}")


def reject_steps(proof, baseline, reject):
    def edit(law, piece, old, new):
        baseline(law)
        assert proof[piece].count(old) == 1
        reject(law, piece, proof[piece].replace(old, new), law)

    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    for law, part, op, old, new in (
            ("appended", "init", "Get", 2, 4),
            ("prepared", "prepare", "Get", 3, 4),
            ("loaded", "text", "Small32", 8, 12),
            ("loaded", "text", "Small32", 12, 8),
            ("suffixed", "suffix", "Get", 4, 2),
            ("forwarded", "args", "Get", 1, 0)):
        edit("DiagnosticNamespace_3a_" + law, "Target_3a_ns__" + part, number(op, old), number(op, new))
    edit("DiagnosticNamespace_3a_signed", "Target_3a_ns__sign", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64")
    edit("DiagnosticNamespace_3a_formed", "Target_3a_ns__pack", ".Wasm_3a_Sub64", ".Wasm_3a_Add64")
    edit("DiagnosticNamespaceLink_3a_current", "DiagnosticNamespace_3a_stack",
         number("TextView", 3), number("TextView", 2))

    # Empty and abort have the same term arity and different meanings.
    edit("DiagnosticNamespace_3a_origin", "TokenSource_3a_tree", ".Goose_3a_EmptyView", ".Goose_3a_Abort")
    edit("DiagnosticNamespace_3a_origin", "TokenSource_3a_tree", ".Semantics_3a_SignedGe", ".Semantics_3a_SignedGt")

    # The empty append must still publish the second revision. Keep
    # every changed statement behind the same original goal.
    targets = [
        ("DiagnosticNamespace_3a_tested", "past", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
        ("DiagnosticNamespace_3a_checked", "span", ".Wasm_3a_Or32", ".Wasm_3a_And32"),
        ("DiagnosticMissing_3a_early", "past", ".Wasm_3a_True32", ".Wasm_3a_False32"),
    ]
    for law, part, op, old, new in (
            ("escaped", "empty", "Set", 5, 4),
            ("escaped", "empty", "EmptyView", 0, 1),
            ("escaped", "empty", "Get", 15, 16),
            ("escaped", "empty", "Br", 1, 0),
            ("added", "add", "AppendText", 32, 34),
            ("forwarded", "args", "Get", 0, 1)):
        targets.append(("DiagnosticMissing_3a_" + law, part, number(op, old), number(op, new)))
    baseline(*sorted({law for law, *_ in targets}))
    for law, part, old, new in targets:
        piece = "Target_3a_ns__" + part
        assert proof[piece].count(old) == 1
        reject(law, piece, proof[piece].replace(old, new), law)
