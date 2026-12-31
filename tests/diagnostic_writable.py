"""Verify the first diagnostic of check_named_writable."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import capture, kernel, wasm

MESSAGE = "writable reference may invalidate a comparison that relies on a non-negative binding"


def lookup_guard(shape, root, lookup_root, c, symbol, index, guard):
    """Match the common signed lookup and its early exit."""
    printer, edits = shape.printer, shape.edits
    n, symbols, chain = shape.n, shape.symbols, shape.chain
    fn = n[root]
    expect(index["kind"] == 10 and index["type_id"] == 5 and symbols[index["symbol"]]["owner"] == root,
           "wrong index binding")
    lookup, (owner, key) = shape.call(n[index["right"]], "check_variable_index", 5)
    expect(lookup["id"] == lookup_root, "wrong variable lookup")
    shape.ref(owner, c)
    shape.ref(key, symbol)
    check, ident = shape.params(lookup, ["&Checker", "i64"])
    limit, reply = shape.statements(n[lookup["right"]])
    test, absent = shape.branch(limit)
    low, high = shape.pair(test, 53)

    def signed(expr, arg, cmp):
        left, right = shape.pair(expr, cmp)
        shape.ref(left, arg)
        shape.op(right, 12, 0, 5)

    signed(low, ident, 39)
    left, count = shape.pair(high, 42)
    shape.ref(left, ident)
    length = n[count["left"]]
    builtin = symbols[count["symbol"]]
    expect(count["kind"] == 20 and count["type_id"] == 5 and length["kind"] == 17
           and length["symbol"] == count["symbol"] and builtin["scope"] == -2
           and printer.text(length) == "len", "wrong lookup table length")
    edits.append((length, "symbol", -1))
    header, = chain(count["first"])
    shape.field(header, check, 9, "variable_lookup", 636, 36)
    missing = shape.returns(absent, lookup)
    shape.op(missing, 18, 22, 5)
    shape.op(n[missing["left"]], 12, 1, 5)
    read = shape.returns(reply, lookup)
    expect(read["kind"] == 22 and read["type_id"] == 5, "wrong index read")
    shape.field(n[read["left"]], check, 9, "variable_lookup", 636, 36)
    shape.ref(n[read["right"]], ident)

    test, stop = shape.branch(guard)
    signed(test, index, 39)
    expect(stop["kind"] == 33 and stop["symbol"] == fn["symbol"] and stop["first"] < 0, "missing early return")
    edits.append((stop, "symbol", -1))


def watcher_guards(shape, watch_root, p, c, index, symbol, token, note, kind):
    """Check all six arguments and the disabled-watcher reads."""
    printer, edits = shape.printer, shape.edits
    n, symbols, chain = shape.n, shape.symbols, shape.chain
    watcher, (prog, owner, slot, key, mode, where) = shape.call(note, "wchk_note_glob_use", 0)
    expect(watcher["id"] == watch_root, "wrong global watch helper")
    for arg, decl in ((prog, p), (owner, c), (slot, index), (key, symbol), (where, token)):
        shape.ref(arg, decl)
    shape.op(mode, 12, kind, 6)
    watch = shape.params(watcher, ["&Program", "&Checker", "i64", "i64", "u8", "i64"])[1]
    track, tail = shape.statements(n[watcher["right"]])
    expect(tail["kind"] == 33 and tail["symbol"] == watcher["symbol"], "missing final watch")
    edits.append((tail, "symbol", -1))
    final, = chain(tail["first"])
    for case in (track, final):
        expect(case["kind"] == 27 and case["third"] == -1, "wrong global watch branch")
        edits.append((case, "third", case["right"]))
    active, _ = shape.pair(n[track["left"]], 52)
    var, zero = shape.pair(active, 42)
    shape.field(var, watch, 135, "watch_inplace_target", 636, 540)
    shape.op(zero, 12, 0, 5)
    rec, _ = shape.pair(n[final["left"]], 52)
    expect(rec["symbol"] >= 0, "missing recording flag")
    flag = n[symbols[rec["symbol"]]["node"]]
    shape.ref(rec, flag)
    expect(flag["kind"] == 10 and flag["type_id"] == 1 and printer.text(flag) == "watch_chk_rec_active"
           and symbols[rec["symbol"]]["owner"] == -1, "wrong recording flag")


def source(printer, root, diagnose, lookup_root, watch_root):
    """Match the variable lookup, inactive watcher guards and first report."""
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    edits = []

    shape = Operands(printer, "writable", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and symbols[fn["symbol"]]["node"] == root
           and printer.text(fn) == "check_named_writable" and fn["left"] == -1, "wrong named writer")
    p, c, symbol, token = shape.params(fn, ["&Program", "&Checker", "i64", "i64"])
    index, guard, note, report, _, _ = shape.statements(n[fn["right"]])
    lookup_guard(shape, root, lookup_root, c, symbol, index, guard)
    watcher_guards(shape, watch_root, p, c, index, symbol, token, note, 3)
    test, action = shape.branch(report)
    use, zero = shape.pair(test, 42)
    shape.op(zero, 12, 0, 5)
    row = n[use["left"]]
    shape.field(n[row["left"]], c, 8, "variables", 636, 32)
    shape.ref(n[row["right"]], index)
    columns = types[row["type_id"]]
    col = chain(columns["first"])[10]
    expect(row["kind"] == 22 and columns["size"] == 131 and use["kind"] == 21 and use["symbol"] == col["id"]
           and use["type_id"] == col["type_id"] == 5 and printer.text(col) == "nonnegative_use"
           and col["integer"] == 52, "wrong comparison marker")
    edits.extend([(col, "integer", 28), (use, "symbol", -1)])
    reporter, (prog, where, msg) = shape.call(action, "diagnose", 0)
    shape.ref(prog, p)
    shape.ref(where, token)
    expect(reporter["id"] == diagnose and msg["kind"] == 14 and printer.text(msg) == f'"{MESSAGE}"',
           "wrong comparison report")
    edits.append((msg, "kind", 12))
    return list({(row["id"], key): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(ir, printer, root, diagnose, lookup_root, watch_root):
    n = printer.nodes
    variable = printer.chain(n[root]["first"])[1]
    checker = printer.types[printer.types[variable["type_id"]]["element"]]
    projection = capture.Projection(ir)
    _, fields, sizes, offsets, width, _ = projection.record_layout(checker, capture=False)
    assert width == 2568 and [(sizes[i], offsets[i]) for i in (8, 9, 135)] == [(24, 92), (24, 116), (8, 2152)]
    variables = printer.types[printer.types[fields[8]["type_id"]]["element"]]
    _, _, sizes, offsets, width, _ = projection.record_layout(variables, capture=False)
    assert width == 131 and sizes[10] == 8 and offsets[10] == 52
    tail = printer.chain(n[n[watch_root]["right"]]["first"])[1]
    flag = n[n[printer.chain(tail["first"])[0]["left"]]["left"]]
    assert projection.global_layout({flag["symbol"]: {}}) == [{"address": 20560}]
    for row, key, wrong in source(printer, root, diagnose, lookup_root, watch_root):
        with altered(row, key, wrong):
            try:
                source(printer, root, diagnose, lookup_root, watch_root)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited named write at {row['id']}.{key}")


def quoted(module, i, diagnose, bodies, linked):
    reader, abi, child = module.body(571)
    assert abi == (bytes([127, 127, 126, 126, 127, 126]), b"") and child["local_groups"] == [[7, "i32"], [2, "i64"]]
    static = wasm.Static(set(), set(), views=set(), longest=120)
    watch = linked(reader, bodies, images=static)
    assert static.ranges == {(20560, 1), (17584, 8), (20860, 24), (20884, 24), (20908, 24)}
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126]), b"") and entry["local_groups"] == [[4, "i64"], [3, "i32"]]
    images = wasm.Static(set(), set(), views=set(), longest=92)
    body = linked(reader, {**bodies, 571: (6, watch)}, images=images)
    assert body.code.count("callee571()") == 1 and body.code.count(f"callee{diagnose}()") == 2
    assert images.views == {(46193, len(MESSAGE)), (46277, 92)}
    image = module.image(46193, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    def block(node):
        assert node[0] == "W.Block"
        return pm.sequence(node[1][0])

    helper = pm.sequence(pm.parse(watch.code))
    assert len(helper) == 23
    inside = block(helper[20])
    assert len(inside) == 7
    outer, = pm.sequence(pm.parse(body.code))
    top = block(outer)
    assert len(top) == 19 and top[14][0] == "W.Call"
    indexed = block(top[6])
    tested = block(indexed[0])
    report = block(top[15])
    assert len(indexed) == 29 and len(tested) == 11 and len(report) == 44
    assert tested[3][0] == "W.If32" and report[-1][0] == "W.Call"
    parts = dict(start=top[:6], sign=tested[:3], limit=pm.sequence(tested[3][1][1]),
                 missing=tested[4:], found=indexed[1:], guard=block(top[7]), note=top[8:14],
                 frame=helper[:20], mask=inside[:4], watch=block(inside[4])[:12],
                 skip=block(inside[4])[12:], flag=block(inside[5]),
                 restore=helper[21:], load=report[:36], check=report[36:40], args=report[40:43], suffix=top[16:])
    extra = f"""
def writable_code() -> W.Code:
  callee{i}()

def writable_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef writable_{part}() -> W.Code:\n  {term}\n"
    return watch.declaration(571) + "\n\n" + body.declaration(i) + extra, dict(entry, image=image, watch=child), watch


def audit(proof, book, raw, entry):
    caller = entry["writable"]
    child = caller["watch"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    kernel.audit_encoding(book, raw, child, 571, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", entry["function_index"]), ("callee", 571)}
    assert functions[571][1] == {("callee", RESOLVER), ("callee", 3068)}
    prefix = "DiagnosticWritable_3a_"
    link = "DiagnosticWritableLink_3a_"
    target = "Target_3a_writable__"
    name = target + "text"
    assert proof[name] == f"{name} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    assert {f"Target_3a_callee{i}", "Target_3a_callee571", "Target_3a_diagnose", "CallerTarget_3a_code",
            target + "suffix", prefix + "send", prefix + "begin"} <= reached(proof, [prefix + "split"])
    for goal in ("below", "beyond", "negative", "trapped"):
        used = reached(proof, [prefix + goal])
        assert {prefix + "split", prefix + "initialized", prefix + "sign", "Wasm_3a_exec"} <= used
        assert prefix + ("advanced" if goal == "trapped" else "early") in used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [link + law])
        assert {link + "connected", prefix + "chosen", "DiagnosticCall_3a_passed",
                "Wasm_3a_exec", "Record_3a_recorded", target + "text", target + "args", "Target_3a_callee571"} <= used
        assert {prefix + name for name in ("sends", "entered", "found", "read", "bound", "branch", "supplied",
                                          "helper", "watch", "frame", "mask", "quiet", "skipped", "returned",
                                          "resumed", "advanced", "load", "tested", "pushed", "cut", "passed",
                                          "inputs", "checker", "stack")} <= used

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
                raise AssertionError(f"accepted edited writer or helper at {at}")

    edits(caller, ((3, 1, 0), (7, 2, 3), (11, 11, 10), (19, 5, 6), (22, 0x53, 0x51),
                   (26, 1, 0), (39, 0xf4, 0xdc), (56, 20, 16), (77, 0x88, 0x87), (78, 0x59, 0x57),
                   (82, 0, 1), (84, 0x7f, 0), (90, 11, 10), (92, 1, 0), (103, 0xf4, 0xdc),
                   (148, 3, 2), (149, 0x74, 0x6c), (160, 4, 5), (166, 0, 1), (174, 0x59, 0x57),
                   (176, 0, 1), (178, 1, 0), (181, 0, 1), (183, 1, 0), (185, 4, 5), (187, 2, 3),
                   (189, 3, 2), (191, 3, 2), (193, 0xbb, 0xba), (206, 0xdc, 0xf4), (250, 0x88, 0x87),
                   (251, 0x5a, 0x59), (261, 11, 12), (269, 0x83, 0x82), (280, 52, 28),
                   (297, 0x59, 0x57), (300, 0, 1), (302, 0, 1), (304, 3, 2), (306, 0xf1, 0xf0),
                   (313, 0x86, 0x87), (401, 28, 52)))
    edits(child, ((1, 0, 1), (5, 16, 8), (13, 7, 6), (75, 0, 1), (79, 4, 5), (83, 0x71, 0x72),
                  (89, 1, 0), (97, 0xe8, 0xe0), (115, 0x59, 0x57), (327, 11, 12), (330, 0, 1),
                  (804, 0xd0, 0xd1), (808, 1, 2), (812, 0x2d, 0x2c), (1466, 0, 1), (1469, 6, 7), (1471, 0, 1)))


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticWritable_3a_"
    target = "Target_3a_writable__"
    edits = [(prefix + "sign", target + "sign", ".Wasm_3a_LtS64", ".Wasm_3a_LeS64"),
             (prefix + "bound", target + "limit", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
             (prefix + "branch", target + "guard", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
             (prefix + "watch", target + "watch", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
             (prefix + "load", target + "load", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
             (prefix + "tested", target + "check", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64")]
    for goal, piece, op, old, new in (
            ("initialized", "start", "Get", 1, 0), ("initialized", "start", "Get", 2, 3),
            ("bound", "limit", "Small32", 116, 92), ("bound", "missing", "Br", 1, 0),
            ("read", "found", "Small32", 116, 92), ("read", "found", "Small32", 3, 2),
            ("read", "found", "Set", 4, 5), ("branch", "guard", "Br", 1, 0),
            ("supplied", "note", "Small32", 3, 2), ("supplied", "note", "Get", 4, 3),
            ("frame", "frame", "Tee", 6, 8), ("mask", "mask", "Get", 4, 3),
            ("watch", "watch", "Get", 1, 0), ("quiet", "flag", "Static32", 80, 81),
            ("helper", "restore", "Get", 6, 7), ("load", "load", "Small32", 52, 28),
            ("load", "load", "Small32", 92, 116), ("tested", "check", "BrIf", 0, 1),
            ("pushed", "args", "Get", 3, 2), ("pushed", "args", "StaticView", 113, 114)):
        edits.append((prefix + goal, target + piece, number(op, old), number(op, new)))
    baseline(*sorted({goal for goal, *_ in edits}))
    for goal, piece, old, new in edits:
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
