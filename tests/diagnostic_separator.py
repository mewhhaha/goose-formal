"""Audit the missing successor diagnostic of lex_separator."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import kernel, wasm

MESSAGE = "invalid numeric separator"


def source(printer, root, diagnose, hex_root):
    """Match the report, its two byte conversions and the short inline peek."""
    n, types, symbols = printer.nodes, printer.types, printer.symbols
    edits = []

    shape = Operands(printer, "separator", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and symbols[fn["symbol"]]["node"] == root
           and printer.text(fn) == "lex_separator" and fn["left"] == -1, "wrong separator routine")
    p, cursor, token, radix = shape.params(fn, ["&Program", "&LexCursor", "i64", "i64"])
    before, after, guard, take = shape.statements(n[fn["right"]])
    for local in (before, after):
        expect(local["kind"] == 10 and local["type_id"] == 5 and symbols[local["symbol"]]["owner"] == root,
               "wrong separator binding")
    hex_fn, (read,) = shape.call(n[before["right"]], "lex_hex", 5)
    again, (lookup,) = shape.call(n[after["right"]], "lex_hex", 5)
    expect(hex_fn["id"] == again["id"] == hex_root, "wrong hex conversion")
    expect(read["kind"] == 22 and read["type_id"] == 6, "wrong preceding byte")
    view = n[read["left"]]
    member = n[view["left"]]
    shape.op(view, 18, 23, types[member["type_id"]]["element"])
    expect(printer.type(view["type_id"]) == "[..]u8#1", "expected byte slice")
    shape.field(member, p, 0, "text", 374, 0)
    at, one = shape.pair(n[read["right"]], 22, 5)
    shape.field(at, cursor, 1, "at", 52, 8)
    shape.op(one, 12, 1, 5)
    peek, (program, lexer, one) = shape.call(lookup, "lex_peek", 6)
    shape.ref(program, p)
    shape.ref(lexer, cursor)
    shape.op(one, 12, 1, 5)
    _, loc, ahead = shape.params(peek, ["&Program", "&LexCursor", "i64"])
    end, stop = shape.branch(shape.statements(n[peek["right"]])[0])
    offset, limit = shape.pair(end, 42)
    at, by = shape.pair(offset, 21, 5)
    shape.field(at, loc, 1, "at", 52, 8)
    shape.ref(by, ahead)
    shape.field(limit, loc, 2, "end", 52, 16)
    shape.op(shape.returns(stop, peek), 12, 0, 6)

    def range_check(expr, arg, lo, hi):
        lower, upper = shape.pair(expr, 52)
        for test, cmp, bound in ((lower, 42, lo), (upper, 41, hi)):
            x, literal = shape.pair(test, cmp)
            shape.ref(x, arg)
            shape.op(literal, 12, bound, 6)

    arg, = shape.params(hex_fn, ["u8"])
    *cases, fallback = shape.statements(n[hex_fn["right"]])
    expect(len(cases) == 3, "missing digit case")
    for test, (lo, hi, base) in zip(cases, ((48, 57, 48), (97, 102, 87), (65, 70, 55))):
        condition, action = shape.branch(test)
        if lo == 48:
            digit, (x,) = shape.call(condition, "lex_digit", 1)
            shape.ref(x, arg)
            char, = shape.params(digit, ["u8"])
            result, = shape.statements(n[digit["right"]])
            range_check(shape.returns(result, digit), char, lo, hi)
        else:
            range_check(condition, arg, lo, hi)
        cast, shift = shape.pair(shape.returns(action, hex_fn), 22, 5)
        expect(cast["kind"] == 45 and cast["type_id"] == 5, "wrong digit conversion")
        shape.ref(n[cast["left"]], arg)
        shape.op(shift, 12, base, 5)
    missing = shape.returns(fallback, hex_fn)
    shape.op(missing, 18, 22, 5)
    shape.op(n[missing["left"]], 12, 1, 5)

    test, send = shape.branch(guard)
    for local, cmp in ((after, 42), (after, 39), (before, 42), (before, 39)):
        if local is before and cmp == 39:
            clause = test
        else:
            test, clause = shape.pair(test, 53)
        operand, bound = shape.pair(clause, cmp)
        shape.ref(operand, local)
        if cmp == 42:
            shape.ref(bound, radix)
        else:
            shape.op(bound, 12, 0, 5)
    reporter, (owner, position, message) = shape.call(send, "diagnose", 0)
    shape.ref(owner, p)
    shape.ref(position, token)
    expect(reporter["id"] == diagnose and message["kind"] == 14 and printer.text(message) == f'"{MESSAGE}"',
           "wrong separator report")
    edits.append((message, "kind", 12))
    _, (owner, lexer) = shape.call(take, "lex_take", 6)
    shape.ref(owner, p)
    shape.ref(lexer, cursor)
    return list({(row["id"], key): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(printer, root, diagnose, hex_root):
    for row, key, wrong in source(printer, root, diagnose, hex_root):
        with altered(row, key, wrong):
            try:
                source(printer, root, diagnose, hex_root)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited separator at {row['id']}.{key}")


def quoted(module, i, diagnose, bodies, linked):
    reader, abi, child = module.body(272)
    assert abi == (bytes([127]), bytes([126])) and child["local_groups"] == [[1, "i64"], [4, "i32"]]
    digit = linked(reader, {})
    assert not digit.calls and "W.DeadCall" not in digit.code
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126]), b"") and entry["local_groups"] == [[7, "i32"], [3, "i64"]]
    images = wasm.Static(set(), set(), views=set(), longest=len(MESSAGE))
    body = linked(reader, {**bodies, 272: (1, digit)}, images=images)
    assert body.code.count("callee272()") == 2 and body.code.count(f"callee{diagnose}()") == 1
    assert images.views == {(34737, len(MESSAGE))}
    image = module.image(34737, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    outer, = pm.sequence(pm.parse(body.code))
    assert outer[0] == "W.Block"
    top = pm.sequence(outer[1][0])
    assert len(top) == 65 and top[41] == top[53] and top[41][0] == "W.Call"
    assert top[51][0] == top[55][0] == "W.Block"
    branch, first, token, argument, report = pm.sequence(top[55][1][0])
    assert branch[0] == "W.Block" and report[0] == "W.Call"
    guard = pm.sequence(branch[1][0])
    assert len(guard) == 16 and guard[7][1][0][0] == "W.BrIf"
    peek, *read = pm.sequence(top[51][1][0])
    assert peek[0] == "W.Block"
    until = pm.sequence(peek[1][0])
    assert until[-6][1][0][0] == "W.BrIf"
    parts = dict(load=top[:41], digit=top[41:42], save=top[42:51], limit=until[:-6],
                 missing=until[-6:], present=read, fetched=top[52:55],
                 sign=guard[:3], radix=guard[4:7], decision=guard[7:], args=[first, token, argument], suffix=top[56:])
    extra = f"""
def separator_code() -> W.Code:
  callee{i}()

def separator_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef separator_{part}() -> W.Code:\n  {term}\n"
    return digit.declaration(272) + body.declaration(i) + extra, dict(entry, image=image, digit=child)


def audit(proof, book, raw, entry):
    caller = entry["separator"]
    child = caller["digit"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    kernel.audit_encoding(book, raw, child, 272, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", entry["function_index"]), ("callee", 272)}
    assert not functions[272][1]
    prefix = "DiagnosticSeparator_3a_"
    link = "DiagnosticSeparatorLink_3a_"
    target = "Target_3a_separator__"
    name = target + "text"
    assert proof[name] == f"{name} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    assert {f"Target_3a_callee{i}", "Target_3a_callee272", "Target_3a_diagnose", "CallerTarget_3a_code",
            target + "present", target + "suffix", prefix + "send", prefix + "start"} <= reached(proof, [prefix + "split"])
    assert {prefix + "split", prefix + "read", "DiagnosticParser_3a_trapped", "Wasm_3a_exec"} <= reached(
        proof, [prefix + "trapped"])
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [link + law])
        assert {link + "connected", prefix + "chosen", "DiagnosticCall_3a_passed",
                "Wasm_3a_exec", "Record_3a_recorded", target + "text", target + "args", "Target_3a_callee272"} <= used
        assert {prefix + name for name in ("sends", "safe", "fetched", "read", "decoded", "checked", "tested",
                                          "short", "absent", "after", "sign", "compare", "rejected", "decision",
                                          "sent", "cut", "passed", "inputs", "record", "stack")} <= used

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
                raise AssertionError(f"accepted edited separator or helper at {at}")

    edits(caller, ((3, 0, 1), (22, 0, 4), (32, 20, 16), (54, 1, 0), (61, 8, 16), (77, 1, 2),
                   (78, 0x7d, 0x7c), (86, 0x5a, 0x58), (93, 0x84, 0x83), (109, 0x2d, 0x2c),
                   (113, 0x90, 0x91), (116, 11, 12), (137, 8, 7), (144, 8, 16), (160, 1, 0),
                   (161, 0x7c, 0x7d), (170, 16, 8), (185, 0x53, 0x57), (187, 0, 1), (189, 0, 1),
                   (197, 1, 0), (306, 0x2d, 0x2c), (319, 4, 5), (321, 0x90, 0x91), (324, 12, 11),
                   (330, 11, 12), (333, 0x53, 0x54), (335, 0, 1), (339, 3, 2), (340, 0x59, 0x57),
                   (342, 0, 1), (344, 12, 11), (347, 0x53, 0x54), (349, 0, 1), (354, 0x53, 0x57),
                   (356, 1, 0), (359, 0, 1), (361, 2, 3), (363, 0xb1, 0xb2), (370, 0x86, 0x87),
                   (378, 1, 0)))
    edits(child, ((7, 0, 1), (29, 48, 47), (30, 0x4f, 0x4e), (36, 57, 56), (37, 0x4d, 0x4c),
                  (56, 48, 49), (61, 1, 0), (68, 0xe1, 0xe2), (76, 0xe6, 0xe5), (85, 0xd7, 0xd8),
                  (91, 1, 0), (98, 0xc1, 0xc2), (106, 0xc6, 0xc5), (115, 55, 56), (120, 1, 0),
                  (123, 0x7f, 0x7e), (134, 1, 2)))


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticSeparator_3a_"
    target = "Target_3a_separator__"
    edits = [(prefix + "read", target + "load", ".Wasm_3a_Sub64", ".Wasm_3a_Add64"),
             (prefix + "read", target + "load", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
             (prefix + "tested", target + "limit", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
             (prefix + "short", target + "missing", ".Wasm_3a_False32", ".Wasm_3a_True32"),
             (prefix + "after", target + "fetched", number("Set", 12), number("Set", 11)),
             (prefix + "sign", target + "sign", ".Wasm_3a_LtS64", ".Wasm_3a_LeS64"),
             (prefix + "compare", target + "radix", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
             (prefix + "split", prefix + "next", number("BrIf", 0), number("BrIf", 1))]
    for goal, piece, op, old, new in (
            ("read", "load", "Get", 1, 0), ("read", "load", "Const64", 1, 0),
            ("checked", "save", "Set", 11, 12), ("tested", "limit", "Small32", 16, 8),
            ("short", "missing", "Br", 1, 0), ("compare", "radix", "Get", 3, 2),
            ("decision", "decision", "Const64", 0, 1), ("sent", "args", "Get", 0, 1),
            ("sent", "args", "Get", 2, 3), ("sent", "args", "StaticView", 49, 50),
            ("split", "present", "Set", 4, 5), ("split", "suffix", "Set", 5, 6)):
        edits.append((prefix + goal, target + piece, number(op, old), number(op, new)))
    for base in (48, 87, 55):
        edits.append((prefix + "decoded", "Target_3a_callee272", number("Const64", base), number("Const64", base + 1)))
    baseline(*sorted({goal for goal, *_ in edits}))
    for goal, piece, old, new in edits:
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
