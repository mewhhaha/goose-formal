"""Verify the first diagnostic of check_nonnegative_rely."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
from diagnostic_writable import lookup_guard, watcher_guards
import proof_machine as pm
from trusted import capture, kernel, wasm

MESSAGE = "comparison relies on a non-negative binding already exposed through a writable reference"


def source(printer, root, diagnose, lookup_root, watch_root):
    """Check the first symbol, the copied row and the report before the backedge."""
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    edits = []
    shape = Operands(printer, "nonnegative check", edits)
    fn = n[root]
    expect(fn["kind"] == 3 and symbols[fn["symbol"]]["node"] == root
           and printer.text(fn) == "check_nonnegative_rely" and fn["left"] == -1, "wrong nonnegative check")
    p, c, proof, token = shape.params(fn, ["&Program", "&Checker", "i64", "i64"])
    symbol, last = shape.statements(n[fn["right"]])
    expect(symbol["kind"] == 10 and symbol["type_id"] == 5 and symbols[symbol["symbol"]]["owner"] == root,
           "wrong symbol binding")
    shape.ref(n[symbol["right"]], proof)
    loop = shape.returns(last, fn)
    expect(loop["kind"] == 28 and loop["third"] == -1, "wrong symbol loop")
    edits.extend([(symbol, "kind", 4), (loop, "kind", 27)])
    key, zero = shape.pair(n[loop["left"]], 42)
    shape.ref(key, symbol)
    shape.op(zero, 12, 0, 5)
    index, guard, value, note, report, _, _ = shape.statements(n[loop["right"]])
    lookup_guard(shape, root, lookup_root, c, symbol, index, guard)
    row = n[value["right"]]
    expect(value["kind"] == 10 and symbols[value["symbol"]]["owner"] == root
           and row["kind"] == 22 and value["type_id"] == row["type_id"], "wrong variable copy")
    edits.extend([(value, "kind", 4), (row, "kind", 21)])
    table = n[row["left"]]
    shape.field(table, c, 8, "variables", 636, 32)
    shape.ref(n[row["right"]], index)
    watcher_guards(shape, watch_root, p, c, index, symbol, token, note, 2)
    test, action = shape.branch(report)
    use, zero = shape.pair(test, 42)
    shape.op(zero, 12, 0, 5)
    shape.ref(n[use["left"]], value)
    columns = types[row["type_id"]]
    col = chain(columns["first"])[8]
    expect(types[table["type_id"]]["element"] == columns["id"] and columns["size"] == 131
           and use["kind"] == 21 and use["symbol"] == col["id"]
           and use["type_id"] == col["type_id"] == 5 and printer.text(col) == "writable_use"
           and col["integer"] == 36, "wrong exposure marker")
    edits.extend([(col, "integer", 52), (use, "symbol", -1)])
    reporter, (prog, where, msg) = shape.call(action, "diagnose", 0)
    shape.ref(prog, p)
    shape.ref(where, token)
    expect(reporter["id"] == diagnose and msg["kind"] == 14 and printer.text(msg) == f'"{MESSAGE}"',
           "wrong comparison report")
    edits.append((msg, "kind", 12))
    return list({(row["id"], key): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(ir, printer, root, diagnose, lookup_root, watch_root):
    # The shared checker, watch flag and variable record are projected
    # by diagnostic_writable.origin on the same captured declarations.
    variable = printer.chain(printer.nodes[root]["first"])[1]
    checker = printer.types[printer.types[variable["type_id"]]["element"]]
    projection = capture.Projection(ir)
    _, fields, sizes, offsets, width, _ = projection.record_layout(checker, capture=False)
    assert width == 2568 and [(sizes[i], offsets[i]) for i in (8, 9, 135)] == [(24, 92), (24, 116), (8, 2152)]
    variables = printer.types[printer.types[fields[8]["type_id"]]["element"]]
    _, _, sizes, offsets, width, _ = projection.record_layout(variables, capture=False)
    assert width == 131 and sizes[8] == 8 and offsets[8] == 36
    for row, key, wrong in source(printer, root, diagnose, lookup_root, watch_root):
        with altered(row, key, wrong):
            try:
                source(printer, root, diagnose, lookup_root, watch_root)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited comparison at {row['id']}.{key}")


def quoted(module, i, diagnose, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126]), b"") and entry["local_groups"] == [[5, "i64"], [5, "i32"]]
    images = wasm.Static(set(), set(), views=set(), longest=len(MESSAGE))
    body = linked(reader, bodies, images=images)
    assert body.code.count("callee571()") == 1 and body.code.count(f"callee{diagnose}()") == 1
    assert images.views == {(46105, len(MESSAGE))}
    image = module.image(46105, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    def block(node):
        assert node[0] == "W.Block"
        return pm.sequence(node[1][0])

    top = pm.sequence(pm.parse(body.code))
    assert len(top) == 25
    outer = block(top[22])
    assert len(outer) == 4
    loop, = block(outer[2])
    assert loop[0] == "W.Loop"
    turn = pm.sequence(loop[1][0])
    assert len(turn) == 75 and turn[60][0] == "W.Call"
    indexed = block(turn[10])
    tested = block(indexed[0])
    report = block(turn[61])
    assert len(indexed) == 29 and len(tested) == 11 and len(report) == 17
    assert tested[3][0] == "W.If32" and report[-1][0] == "W.Call"
    assert pm.show(outer[3][1][0]) == "W.Br{0n}"
    parts = dict(frame=top[:22], seed=outer[:2], test=turn[:4], start=turn[4:10],
                 sign=tested[:3], limit=pm.sequence(tested[3][1][1]),
                 missing=tested[4:], found=indexed[1:], keep=turn[11:13], guard=block(turn[13]),
                 take=turn[14:46], copy=turn[46:54], note=turn[54:60],
                 load=report[:10], check=report[10:13], args=report[13:16],
                 suffix=turn[62:], restore=top[23:])
    extra = f"""
def rely_code() -> W.Code:
  callee{i}()

def rely_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef rely_{part}() -> W.Code:\n  {term}\n"
    return body.declaration(i) + extra, dict(entry, image=image)


def audit(proof, book, raw, entry):
    caller = entry["rely"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", entry["function_index"]), ("callee", 571)}
    prefix = "DiagnosticRely_3a_"
    link = "DiagnosticRelyLink_3a_"
    target = "Target_3a_rely__"
    name = target + "text"
    assert proof[name] == f"{name} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    for goal in ("split", "unfolded"):
        used = reached(proof, [prefix + goal])
        assert {f"Target_3a_callee{i}", "Target_3a_callee571", "Target_3a_diagnose", "CallerTarget_3a_code",
                prefix + "turn", prefix + "report", target + "suffix", target + "restore"} <= used
    assert {prefix + "turn", "Wasm_3a_peak", "Target_3a_callee571"} <= reached(proof, [prefix + "reservation"])
    assert {"Wasm_3a_allowance", target + "code"} <= reached(proof, [prefix + "budget"])
    early = "DiagnosticRelyExit_3a_"
    for goal in ("below", "beyond", "negative", "trapped"):
        used = reached(proof, [early + goal])
        assert {early + "complete", early + "run", prefix + "unfolded", prefix + "frame", prefix + "seed",
                prefix + "test__symbol", target + "restore", "Wasm_3a_budgeted"} <= used
        if goal in ("beyond", "negative"):
            assert early + "stop" in used
        if goal == "trapped":
            assert {prefix + "take", "DiagnosticThreadExit_3a_short"} <= used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [link + law])
        assert {link + "connected", prefix + "chosen", "DiagnosticCall_3a_passed",
                "Wasm_3a_exec", "Wasm_3a_limited__in", "Record_3a_recorded", target + "text", target + "args",
                "DiagnosticWritable_3a_helper", "Target_3a_callee571"} <= used
        assert {prefix + name for name in ("sends", "entered", "found", "read", "bound", "branch", "supplied",
                                          "frame", "seed", "stepped", "guarded", "transfer", "take", "copied",
                                          "observe", "mask", "watch", "quiet", "skipped", "returned", "resumed",
                                          "load", "tested", "sent", "passed", "reached", "inputs", "checker", "row")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 136, 128), (12, 73, 75), (74, 10, 9), (84, 2, 3), (92, 5, 6),
                         (95, 83, 85), (97, 1, 0), (99, 1, 0), (118, 83, 85), (135, 244, 220),
                         (174, 89, 87), (188, 1, 0), (199, 244, 220), (244, 3, 2), (256, 4, 5),
                         (274, 89, 87), (278, 3, 2), (293, 220, 244), (338, 90, 88), (356, 131, 130),
                         (385, 131, 130), (392, 0, 1), (394, 1, 0), (396, 6, 5), (398, 5, 6),
                         (400, 2, 3), (402, 3, 2), (404, 187, 188), (411, 131, 130), (417, 36, 52),
                         (434, 83, 85), (436, 0, 1), (438, 0, 1), (440, 3, 2), (442, 153, 154),
                         (449, 134, 135), (463, 52, 36), (866, 0, 1), (873, 9, 10)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited check_nonnegative_rely at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticRely_3a_"
    target = "Target_3a_rely__"
    edits = []
    for goal, piece, old, new in (
            ("test__symbol", "test", "LtS64", "LeS64"), ("sign", "sign", "LtS64", "LeS64"),
            ("bound", "limit", "GeS64", "GtS64"), ("branch", "guard", "GeS64", "GtS64"),
            ("take", "take", "Ge64", "Gt64"), ("tested", "check", "LtS64", "LeS64")):
        edits.append((prefix + goal, target + piece, ".Wasm_3a_" + old, ".Wasm_3a_" + new))
    for goal, piece, op, old, new in (
            ("frame", "frame", "Small32", 136, 128), ("seed", "seed", "Get", 2, 3),
            ("test__symbol", "test", "BrIf", 1, 0), ("initialized", "start", "Get", 1, 0),
            ("initialized", "start", "Get", 5, 6), ("bound", "limit", "Small32", 116, 92),
            ("bound", "missing", "Br", 1, 0), ("read", "found", "Small32", 116, 92),
            ("read", "found", "Small32", 3, 2), ("read", "found", "Set", 4, 5),
            ("branch", "guard", "Br", 3, 2), ("take", "take", "Small32", 92, 116),
            ("copied", "copy", "Get", 11, 12), ("copied", "copy", "Get", 12, 11),
            ("supplied", "note", "Small32", 2, 3), ("supplied", "note", "Get", 5, 6),
            ("supplied", "note", "Get", 6, 5), ("supplied", "note", "Get", 3, 4),
            ("load", "load", "Small32", 36, 52), ("tested", "check", "BrIf", 0, 1),
            ("sent", "args", "Get", 3, 2), ("sent", "args", "StaticView", 25, 26)):
        edits.append((prefix + goal, target + piece, number(op, old), number(op, new)))
    for goal, piece, op, old, new in (("mask", "mask", "Get", 4, 3), ("watch", "watch", "Get", 1, 0),
                                      ("quiet", "flag", "Static32", 80, 81)):
        edits.append((prefix + goal, "Target_3a_writable__" + piece, number(op, old), number(op, new)))
    baseline(*sorted({goal for goal, *_ in edits}))
    for goal, piece, old, new in edits:
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
