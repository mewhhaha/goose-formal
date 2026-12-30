"""No active exit matches a labelled break or continue."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
import proof_machine as pm
import record_diagnostic as record
from trusted import kernel, wasm

MESSAGE = "wasm: loop or block exit has no active target"


def sections(code, i, image):
    def child(ops, index):
        assert ops[index][0] in ("W.Block", "W.Loop")
        return pm.sequence(ops[index][1][0])

    outer = pm.sequence(pm.parse(code))
    top = child(outer, 38)
    assert len(outer) == 41 and len(top) == 68
    loop = child(top, 56)
    assert len(loop) == 1 and loop[0][0] == "W.Loop"
    steps = child(loop, 0)
    assert len(steps) == 127
    named, test = child(steps, 51), child(steps, 52)
    again = child(test, 3)
    assert len(named) == 39 and len(test) == 75
    assert pm.show(named[-1][1][0]) == "W.Br{1n}" and pm.show(again[-1][1][0]) == "W.Br{2n}"
    error = child(top, 67)
    assert len(error) == 5 and error[4][0] == "W.Call"
    parts = {"frame": outer[:38], "close": outer[39:], "node": top[:35], "init": top[35:56],
             "test": steps[:4], "decrement": steps[4:8], "frame_at": steps[8:10],
             "take": steps[10:43], "copy": steps[43:51], "negative": named[:13],
             "equal": named[13:36], "next": named[36:], "continuing": test[:3],
             "again": again[:13], "skip": again[13:], "resume": test[4:], "leave": steps[53:], "turn": steps,
             "failure": top[57:67], "parallel": child(error, 0), "send": error[1:4]}
    extra = f"""
def break_code() -> W.Code:
  callee{i}()

def break_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef break_{part}() -> W.Code:\n  {term}\n"
    return extra


def quoted(module, i, cg, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 127, 126, 127]), b"") and entry["local_groups"] == [[14, "i32"], [3, "i64"]]
    images = wasm.Static(set(), set(), views=set())
    body = linked(reader, bodies, images=images)
    assert body.calls.count([cg, 3]) == 1
    assert body.code.count(f"callee{record.FORWARD}()") == 2
    assert images.views == {(84038, len(MESSAGE))}
    image = module.image(*next(iter(images.views)))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    return body.declaration(i) + sections(body.code, i, image), dict(entry, image=image)


def source(printer, root, body):
    """Check both continue edges and the fall-through call in the checked IR."""
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    fn = n[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "cg_break" and symbols[fn["symbol"]]["node"] == root
           and fn["left"] == -1, "wrong exit dispatcher")
    params = chain(fn["first"])
    expect([printer.text(f) for f in params] == ["p", "m", "f", "node", "continuing"]
           and [printer.type(f["type_id"]) for f in params] == ["&Program", "&CgModule", "&CgBody", "i64", "bool"]
           and all(f["kind"] == 4 for f in params), "wrong exit dispatcher inputs")
    p, _, f, node, continuing = params

    def binding(ref, decl):
        symbol = symbols[decl["symbol"]]
        expect(ref["kind"] == 17 and ref["symbol"] == decl["symbol"] and symbol["node"] == decl["id"]
               and symbol["owner"] == root and ref["type_id"] == decl["type_id"] == symbol["type_id"],
               "wrong exit argument")

    def deref(expr):
        ref = n[expr["left"]]
        pointer = types[ref["type_id"]]
        expect(expr["kind"] == 18 and expr["integer"] == 23 and pointer["kind"] == 7
               and pointer["size"] == 4 and pointer["element"] == expr["type_id"], "wrong exit reference")
        return ref

    def field(expr, owner, size, ordinal, name, offset, indirect=True):
        base = n[expr["left"]]
        layout = types[base["type_id"]]
        decl = chain(layout["first"])[ordinal]
        expect(layout["kind"] == 8 and layout["size"] == size and decl["kind"] == 6 and printer.text(decl) == name
               and decl["integer"] == offset and expr["kind"] == 21 and expr["symbol"] == decl["id"]
               and expr["type_id"] == decl["type_id"], "changed exit field " + name)
        binding(deref(base) if indirect else base, owner)
        return decl

    def table(data, owner):
        column = deref(data)
        if owner is p:
            access = field(column, p, 374, 4, "nodes", 16)
            spelling = "[..]Node#64"
        else:
            access = field(column, f, 361, 7, "exits", 25)
            spelling = "[..]CgExit#80"
        expect(printer.type(data["type_id"]) == spelling, "changed exit table")
        return access

    def at(index, owner, position):
        data = n[index["left"]]
        expect(index["kind"] == 22 and index["type_id"] == types[data["type_id"]]["element"], "wrong row")
        binding(n[index["right"]], position)
        return table(data, owner)

    def binary(expr, op, left, right, zero=True):
        a, b = n[expr["left"]], n[expr["right"]]
        expect(expr["kind"] == 19 and expr["integer"] == op and expr["type_id"] == 1
               and (a["type_id"], b["type_id"]) == (left, right), "wrong exit predicate")
        if zero:
            expect(b["kind"] == 12 and b["integer"] == 0, "wrong exit limit")
        return a, b

    def arm(branch):
        block = n[branch["right"]]
        expect(branch["kind"] == 27 and branch["third"] == -1 and block["kind"] == 11, "changed exit guard")
        return chain(block["first"])

    block = n[fn["right"]]
    local, cursor, loop, report = chain(block["first"])
    expect(block["kind"] == 11 and local["kind"] == cursor["kind"] == 10 and local["flags"] == 256
           and cursor["flags"] == 257 and printer.type(local["type_id"]) == "&Node", "changed exit setup")
    address = n[local["right"]]
    index = n[address["left"]]
    expect(address["kind"] == 18 and address["integer"] == 49 and address["type_id"] == local["type_id"]
           and index["type_id"] == types[local["type_id"]]["element"], "wrong node reference")
    nodes = at(index, p, node)
    length = n[cursor["right"]]
    builtin = n[length["left"]]
    target = symbols[builtin["symbol"]]
    expect(length["kind"] == 20 and length["symbol"] == builtin["symbol"] and builtin["kind"] == 17
           and printer.text(builtin) == printer.tokens[target["name_token"]]["text"] == "len"
           and target["scope"] == -2 and target["node"] == -1 and length["type_id"] == cursor["type_id"] == 5,
           "wrong exit count")
    items, = chain(length["first"])
    exits = table(items, f)
    test = n[loop["left"]]
    binding(binary(test, 40, 5, 5)[0], cursor)
    inside = n[loop["right"]]
    expect(loop["kind"] == 28 and inside["kind"] == 11, "wrong exit scan")
    step, row, labels, mode, *_ = chain(inside["first"])
    expect(step["kind"] == 36 and step["integer"] == 35 and step["right"] == -1, "expected decrement")
    binding(n[step["left"]], cursor)
    lookup = n[row["right"]]
    expect(row["kind"] == 10 and row["flags"] == 256 and row["type_id"] == lookup["type_id"], "wrong exit copy")
    at(lookup, f, cursor)
    both = n[labels["left"]]
    nonnegative, different = binary(both, 52, 1, 1, False)
    first, _ = binary(nonnegative, 42, 4, 4)
    other, second = binary(different, 38, 5, 4, False)
    for t, width in ((types[4], 32), (types[5], 64)):
        expect(t["kind"] == 3 and t["count"] == width and t["size"] * 8 == width and t["flags"] == 0,
               "changed signed exit width")
    symbol = field(first, local, 64, 11, "symbol", 52)
    field(second, local, 64, 11, "symbol", 52)
    label = field(other, row, 80, 2, "node", 16, False)
    mismatch, = arm(labels)
    switch = n[mode["left"]]
    binding(switch, continuing)
    inactive = arm(mode)[0]
    negative = n[inactive["left"]]
    value, _ = binary(negative, 39, 5, 5)
    again = field(value, row, 80, 1, "again", 8, False)
    skip, = arm(inactive)
    expect(all(j["kind"] == 35 and j["symbol"] == loop["id"] for j in (mismatch, skip)), "wrong continue")
    name = n[report["left"]]
    expect(report["kind"] == 20 and report["type_id"] == 0 and name["kind"] == 17
           and printer.text(name) == "cg_body_fail" and name["symbol"] == report["symbol"] == n[body]["symbol"]
           and symbols[name["symbol"]]["node"] == body, "wrong exit reporter")
    args = chain(report["first"])
    expect([a["type_id"] for a in args] == [a["type_id"] for a in chain(n[body]["first"])], "wrong exit call")
    owner, receiver, position, literal = args
    binding(owner, p)
    binding(receiver, f)
    binding(position, node)
    expect(literal["kind"] == 14 and printer.text(literal) == f'"{MESSAGE}"', "wrong exit message")
    return [(nodes, "integer", 20), (address, "integer", 23), (index, "right", step["left"]),
            (exits, "integer", 21), (length, "symbol", fn["symbol"]), (cursor, "flags", 256),
            (test, "integer", 42), (n[test["right"]], "integer", 1), (step, "integer", 34),
            (lookup, "right", index["right"]), (types[row["type_id"]], "size", 72),
            (both, "integer", 53), (nonnegative, "integer", 40), (symbol, "integer", 48),
            (types[4], "count", 64), (different, "integer", 37), (label, "integer", 8),
            (second, "symbol", label["id"]), (mismatch, "symbol", root), (switch, "symbol", node["symbol"]),
            (negative, "integer", 41), (again, "integer", 16), (skip, "kind", 34),
            (report, "symbol", fn["symbol"]), (owner, "symbol", f["symbol"]), (receiver, "symbol", p["symbol"]),
            (position, "symbol", cursor["symbol"]), (printer.tokens[literal["token"]], "text", '"changed"')]


def origin(printer, root, body):
    for row, key, wrong in source(printer, root, body):
        with altered(row, key, wrong):
            try:
                source(printer, root, body)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited cg_break at {row['id']}.{key}")


def audit(proof, book, raw, entry):
    caller, target = entry["exit"], entry["callers"][0]["function_index"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    assert functions[i][1] == {("callee", RESOLVER), ("callee", record.FORWARD), ("callee", target)}
    field = "Target_3a_break__text"
    assert proof[field] == f"{field} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    prefix = "DiagnosticBreak_3a_"
    for law in ("split", "quoted"):
        used = reached(proof, [prefix + law])
        assert {f"Target_3a_callee{i}", f"Target_3a_callee{target}", "Target_3a_break__close"} <= used
    assert {prefix + k for k in ("split", "frame", "fetched")} <= reached(proof, [prefix + "trapped"])
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, ["DiagnosticBreakLink_3a_" + law])
        assert {"DiagnosticBreakLink_3a_linked", "DiagnosticFailure_3a_passed",
                "DiagnosticCall_3a_passed", "Record_3a_recorded", "Wasm_3a_restarts",
                "DiagnosticAvailable_3a_data", field} <= used
        assert {prefix + k for k in ("frame", "fetched", "read", "prepared", "serial", "sent")} <= used
        assert {"DiagnosticBreakWalk_3a_" + k for k in (
            "delivered", "walk", "turn", "stop", "read", "checked", "copied", "forwarded")} <= used
        assert {"DiagnosticBreakGuard_3a_" + k for k in (
            "skipped", "diff", "unnamed", "equal", "inactive")} <= used
        assert {"DiagnosticBreakStep_3a_" + k for k in (
            "tested", "step", "destination", "taken", "copied", "signed", "compared",
            "next", "continuing", "again", "skip")} <= used

    start = caller["instruction_offset"]
    for at, old, new in ((5, 0xe0, 0xd0), (114, 4, 3), (130, 16, 20), (182, 0x5a, 0x56), (200, 6, 5),
                         (214, 25, 21), (259, 0x88, 0x87), (274, 0x57, 0x55), (276, 1, 0), (281, 0x7d, 0x7c),
                         (285, 6, 7), (297, 25, 21), (349, 0x5a, 0x56), (367, 0xd0, 0xc0),
                         (380, 12, 13), (388, 13, 12), (396, 0xd0, 0xc0),
                         (413, 52, 48), (430, 0x48, 0x49), (442, 16, 8), (466, 52, 48),
                         (481, 0xac, 0xad), (482, 0x51, 0x52), (490, 1, 0), (495, 9, 8),
                         (510, 8, 16), (527, 0x59, 0x55), (535, 2, 1), (1049, 0xfc, 0xfd),
                         (1985, 0xfc, 0xfd), (2108, 0, 1), (2120, 3, 2), (2124, 0xc6, 0xc7),
                         (2149, 0xe1, 0xe2), (2177, 0xe2, 0xe1), (2211, 6, 7), (2213, 19, 20),
                         (2215, 20, 19), (2217, 0xcf, 0xd0), (2222, 5, 6)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, i)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited cg_break at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    before = "DiagnosticBreak_3a_"
    step = "DiagnosticBreakStep_3a_"
    walk = "DiagnosticBreakWalk_3a_"
    edits = []
    for goal, part, op, old, new in (
            (before + "frame", "frame", "Small32", 96, 80),
            (before + "fetched", "node", "Small32", 16, 20),
            (before + "prepared", "init", "Small32", 25, 21),
            (step + "tested", "test", "BrIf", 1, 0),
            (step + "destination", "frame__at", "Get", 6, 7),
            (step + "taken", "take", "Small32", 25, 21),
            (step + "copied", "copy", "Get", 13, 12),
            (step + "signed", "negative", "Small32", 52, 48),
            (step + "compared", "equal", "Small32", 16, 8),
            (step + "compared", "equal", "Small32", 52, 48),
            (step + "next", "next", "Br", 1, 0),
            (step + "continuing", "continuing", "Get", 9, 8),
            (step + "skip", "skip", "Br", 2, 1),
            (walk + "copied", "failure", "Get", 3, 2),
            (walk + "copied", "failure", "StaticView", 70, 71),
            (before + "serial", "parallel", "Small32", 97, 98),
            (before + "sent", "send", "Get", 6, 7),
            (before + "sent", "send", "Get", 19, 20),
            (before + "sent", "send", "Get", 20, 19)):
        edits.append((goal, part, number(op, old), number(op, new)))
    edits.extend([(step + "step", "decrement", ".Wasm_3a_Sub64", ".Wasm_3a_Add64"),
                  (step + "taken", "take", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                  (step + "signed", "negative", ".Wasm_3a_LtS32", ".Wasm_3a_Lt32"),
                  (step + "compared", "equal", ".Wasm_3a_Eq64", ".Wasm_3a_Ne64"),
                  (step + "again", "again", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64")])
    baseline(before + "budget", *(sorted({goal for goal, *_ in edits})))
    for goal, part, old, new in edits:
        piece = "Target_3a_break__" + part
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), part)
    for goal, piece, at, column in (
            (before + "fetched", "DiagnosticAvailable_3a_data", 52, 11),
            (step + "again", before + "columns", 8, 1),
            (step + "compared", before + "columns", 16, 2)):
        key = number("Column", at) + " (" + kernel.nat(column) + ","
        assert proof[piece].count(key) == 1
        reject(goal, piece, proof[piece].replace(key, key.replace(kernel.nat(column) + ",", kernel.nat(0) + ",")),
               "wrong row column")
