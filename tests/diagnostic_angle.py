"""Check rejection, split-token and ordinary acceptance in parse_angle_end."""
from diagnostic_call import RESOLVER, altered, expect
from changes import reached
import proof_machine as pm
from trusted import capture, kernel, syntax, wasm
from trusted.layout import Reader

MESSAGE = "expected > to close type argument list"


def source(printer, root, accept, kind, parse, advance, refresh):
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
    arg, want = chain(nodes[accept]["first"])
    body = nodes[nodes[accept]["right"]]
    expect(body["kind"] == 11 and arg["type_id"] == cursor["type_id"] and want["type_id"] == 5,
           "expected parse_accept on the same cursor layout")
    prefix, consume, success = chain(body["first"])
    mismatch, (early,) = branch(prefix)
    expect(mismatch["kind"] == 19 and mismatch["integer"] == 38 and mismatch["type_id"] == 1
           and mismatch["aux"] == 5, "wrong acceptance test")
    actual, = call(nodes[mismatch["left"]], kind, 5)
    parameter(actual, arg)
    parameter(nodes[mismatch["right"]], want)
    no, = returned(early, accept)
    expect(no["kind"] == 15 and no["type_id"] == 1 and no["integer"] == 0 and printer.text(no) == "false",
           "expected false")
    # On a match, parse_accept consumes one token before returning true.
    ref, = call(consume, advance, 5)
    parameter(ref, arg)
    passed, = returned(success, accept)
    expect(passed["kind"] == 15 and passed["type_id"] == passed["integer"] == 1
           and printer.text(passed) == "true", "expected true after advancing")
    accept_result = nodes[nodes[accept]["left"]]
    advance_result = nodes[nodes[advance]["left"]]
    expect(accept_result["kind"] == advance_result["kind"] == 38 and accept_result["type_id"] == 1
           and advance_result["type_id"] == 5, "wrong parser results")
    current, = chain(nodes[advance]["first"])
    steps = nodes[nodes[advance]["right"]]
    expect(current["type_id"] == cursor["type_id"] and steps["kind"] == 11, "wrong advance layout")

    def field_of(use, number, name, offset, ty, owner=current):
        field = fields[number]
        ref = nodes[use["left"]]
        expect(field["kind"] == 6 and field["integer"] == offset and printer.text(field) == name
               and use["kind"] == 21 and use["symbol"] == field["id"]
               and field["type_id"] == use["type_id"] == ty and ref["kind"] == 18
               and ref["integer"] == 23 and ref["type_id"] == layout["id"], "wrong advance field")
        parameter(nodes[ref["left"]], owner)

    def operation(op, number, ty):
        expect(op["kind"] == 19 and op["integer"] == number and op["type_id"] == ty
               and op["aux"] == 5, "wrong advance operation")
        return nodes[op["left"]], nodes[op["right"]]

    def assign(op):
        expect(op["kind"] == 36 and op["integer"] == 36, "wrong advance store")
        return nodes[op["left"]], nodes[op["right"]]

    old, clear, new, gate, result = chain(steps["first"])
    for local in (old, new):
        expect(local["kind"] == 10 and local["type_id"] == 5 and local["flags"] == 256,
               "wrong cursor position binding")
    field_of(nodes[old["right"]], 1, "at", 8, 5)
    half, off = assign(clear)
    field_of(half, 9, "half_angle", 37, 1)
    expect(off["kind"] == 15 and off["type_id"] == 1 and off["integer"] == 0
           and printer.text(off) == "false", "expected half-angle reset")
    increment = nodes[new["right"]]
    previous, amount = operation(increment, 21, 5)
    parameter(previous, old)
    expect(amount["kind"] == 12 and amount["type_id"] == 5 and amount["integer"] == 1
           and printer.text(amount) == "1", "expected one token")
    before = nodes[gate["left"]]
    at, limit = operation(before, 39, 1)
    parameter(at, new)
    field_of(limit, 2, "end", 16, 5)
    inside, outside = nodes[gate["right"]], nodes[gate["third"]]
    expect(gate["kind"] == 27 and inside["kind"] == outside["kind"] == 11, "wrong cursor limit branch")
    move, update, recheck = chain(inside["first"])
    dest_at, index = assign(move)
    field_of(dest_at, 1, "at", 8, 5)
    parameter(index, new)
    cache, load = assign(update)
    field_of(cache, 4, "kind", 32, 6)
    table = printer.types[fields[3]["type_id"]]
    row = printer.types[table["element"]]
    key = chain(row["first"])[7]
    sub = nodes[load["left"]]
    expect(table["kind"] == 6 and table["array_kind"] == 5 and table["size"] == 8
           and row["kind"] == 8 and printer.type(row["id"]) == "Token" and row["size"] == 32
           and key["kind"] == 6 and key["integer"] == 30 and printer.text(key) == "kind"
           and load["kind"] == 21 and load["type_id"] == key["type_id"] == 6 and load["symbol"] == key["id"]
           and sub["kind"] == 22 and sub["type_id"] == row["id"], "wrong cursor token kind")
    field_of(nodes[sub["left"]], 3, "tokens", 24, table["id"])
    parameter(nodes[sub["right"]], new)
    invalid, (retry,) = branch(recheck)
    cached, bad = operation(invalid, 37, 1)
    field_of(cached, 4, "kind", 32, 6)
    bad_kind = const(bad, "T_INVALID", 255)
    fallback, = chain(outside["first"])
    for alternate in (retry, fallback):
        actual_cursor, = call(alternate, refresh, 0)
        parameter(actual_cursor, current)
    original, = returned(result, advance)
    parameter(original, old)
    # The two refresh entries share the same loop and publications.
    reader, = chain(nodes[refresh]["first"])
    loop_body = nodes[nodes[refresh]["right"]]
    expect(reader["type_id"] == cursor["type_id"] and loop_body["kind"] == 11, "wrong refresh layout")
    stop, tokens, position, default, visit, save, publish = chain(loop_body["first"])
    for local, ty, flags in ((stop, 5, 256), (tokens, table["id"], 256), (position, 5, 257), (default, 6, 257)):
        expect(local["kind"] == 10 and local["type_id"] == ty and local["flags"] == flags, "wrong refresh local")
    field_of(nodes[stop["right"]], 2, "end", 16, 5, reader)
    field_of(nodes[tokens["right"]], 3, "tokens", 24, table["id"], reader)
    field_of(nodes[position["right"]], 1, "at", 8, 5, reader)
    cast = nodes[default["right"]]
    byte = nodes[cast["right"]]
    expect(cast["kind"] == 45 and byte["kind"] == 38 and cast["type_id"] == byte["type_id"] == 6,
           "expected a byte cast")
    eof = const(nodes[cast["left"]], "T_EOF", 0)
    refresh_test, (first_token, scan) = branch(visit)
    actual_at, actual_end = operation(refresh_test, 39, 1)
    parameter(actual_at, position)
    parameter(actual_end, stop)
    # Both reads use the current local index. Only the loop body
    # increments that index, immediately before its read.
    def kind_at(stmt):
        local, field = assign(stmt)
        parameter(local, default)
        index = nodes[field["left"]]
        expect(field["kind"] == 21 and field["type_id"] == 6 and field["symbol"] == key["id"]
               and index["kind"] == 22 and index["type_id"] == row["id"], "wrong refresh row")
        parameter(nodes[index["left"]], tokens)
        parameter(nodes[index["right"]], position)
        return local, field, index

    target_kind, read, get = kind_at(first_token)
    condition = nodes[scan["left"]]
    expect(scan["kind"] == 28 and scan["third"] == -1 and nodes[scan["right"]]["kind"] == 11
           and condition["kind"] == 19 and condition["integer"] == 52 and condition["type_id"] == 1,
           "wrong refresh loop")
    equals = nodes[condition["left"]]
    current_kind, invalid_key = operation(equals, 37, 1)
    parameter(current_kind, default)
    const(invalid_key, "T_INVALID", 255)
    has_next = nodes[condition["right"]]
    successor, boundary = operation(has_next, 39, 1)
    prior, one = operation(successor, 21, 5)
    parameter(prior, position)
    parameter(boundary, stop)
    expect(one["kind"] == 12 and one["type_id"] == 5 and one["integer"] == 1
           and printer.text(one) == "1", "wrong lookahead")
    step, reload = chain(nodes[scan["right"]]["first"])
    expect(step["kind"] == 36 and step["integer"] == 34 and step["right"] == -1, "wrong refresh step")
    parameter(nodes[step["left"]], position)
    local_kind, reread, following = kind_at(reload)
    location, saved = assign(save)
    field_of(location, 1, "at", 8, 5, reader)
    parameter(saved, position)
    dest_kind, final = assign(publish)
    field_of(dest_kind, 4, "kind", 32, 6, reader)
    parameter(final, default)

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
            (msg, "token", yes["token"]), (consume, "symbol", test["symbol"]), (passed, "integer", 0),
            (accept_result, "type_id", 5), (advance_result, "type_id", 1), (key, "kind", 10),
            (old, "flags", 0), (clear, "integer", 26), (off, "integer", 1), (increment, "integer", 22),
            (previous, "symbol", new["symbol"]), (amount, "integer", 2), (before, "integer", 40),
            (limit, "symbol", fields[1]["id"]), (dest_at, "symbol", fields[2]["id"]),
            (index, "symbol", old["symbol"]), (cache, "symbol", fields[9]["id"]),
            (nodes[sub["right"]], "symbol", old["symbol"]), (key, "integer", 31), (row, "size", 31),
            (invalid, "integer", 38), (bad_kind, "integer", 254), (retry, "symbol", consume["symbol"]),
            (fallback, "symbol", consume["symbol"]), (original, "symbol", new["symbol"]),
            (nodes[stop["right"]], "symbol", fields[1]["id"]), (nodes[tokens["right"]], "symbol", fields[4]["id"]),
            (nodes[position["right"]], "symbol", fields[2]["id"]), (default, "flags", 256), (cast, "kind", 38),
            (byte, "type_id", 5), (eof, "integer", 1), (visit, "third", publish["id"]), (refresh_test, "integer", 40),
            (actual_at, "symbol", stop["symbol"]), (actual_end, "symbol", position["symbol"]),
            (first_token, "integer", 26), (target_kind, "symbol", position["symbol"]),
            (read, "symbol", fields[4]["id"]), (get, "kind", 21),
            (nodes[get["left"]], "symbol", position["symbol"]), (nodes[get["right"]], "symbol", stop["symbol"]),
            (scan, "kind", 27), (condition, "integer", 53), (equals, "integer", 38),
            (current_kind, "symbol", position["symbol"]), (invalid_key, "symbol", gt["symbol"]),
            (has_next, "integer", 40), (successor, "integer", 22), (one, "integer", 2),
            (prior, "symbol", stop["symbol"]), (boundary, "symbol", position["symbol"]),
            (step, "integer", 35), (step, "right", one["id"]), (nodes[step["left"]], "symbol", stop["symbol"]),
            (reload, "integer", 26), (local_kind, "symbol", position["symbol"]), (reread, "symbol", fields[4]["id"]),
            (following, "kind", 21), (nodes[following["left"]], "symbol", position["symbol"]),
            (nodes[following["right"]], "symbol", stop["symbol"]),
            (location, "symbol", fields[2]["id"]), (saved, "symbol", stop["symbol"]),
            (dest_kind, "symbol", fields[9]["id"]), (final, "symbol", position["symbol"])]


def origin(ir, printer, root, accept, kind, parse, advance, refresh):
    for row, key, wrong in source(printer, root, accept, kind, parse, advance, refresh):
        with altered(row, key, wrong):
            try:
                source(printer, root, accept, kind, parse, advance, refresh)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited parse_angle_end at {row['id']}.{key}")
    cap = capture.capture_root(ir, kind)
    syntax.check_syntax(cap.evidence, cap.checked_rows, syntax.collect(cap.checked_rows, ir["sources"]))
    assert cap.evidence["function"] == "parse_kind"
    assert [(f["ordinal"], f["name"], f["offset"]) for f in cap.projected["observed"]] == [
        (4, "kind", 32), (9, "half_angle", 37)]
    return cap


def block(pair, count):
    tag, args = pair
    assert tag == "W.Block"
    code = pm.sequence(args[0])
    assert len(code) == count
    return code


def idle_declaration(module, i, parse, bodies, linked, views, source):
    # Quote a second copy of this function with both loop guards live.
    # The default idle-loop reader stops after the first br_if 1. In the
    # last-token case the second operand of && may also be evaluated.
    reader, _, _ = module.body(i)
    images = wasm.Static(set(), set(), views=set())
    idle = linked(reader, bodies, images=images, loops=2)
    assert idle.instructions == source.instructions and idle.calls.count([parse, 3]) == 1
    assert idle.split is None and idle.code.count("W.Unentered{") == 2 and images.views == views

    tree = pm.parse(idle.code)
    top, = pm.sequence(tree)
    first = block(block(top, 6)[0], 9)
    accept = block(first[4], 7)
    cases = block(block(accept[1], 34)[30], 2)
    above = block(cases[0], 77)
    scan = block(block(cases[1], 66)[37], 37)
    (loop, (head,)), = block(scan[36], 1)
    guard = pm.sequence(head)
    assert loop == "W.Loop" and len(guard) == 6 and guard[5][0] == "W.Step"
    raw, = guard[5][1]
    assert raw[0] == "W.Unentered" and len(raw[2]) == 1
    tail = Reader(bytes(int(n[:-1]) for n in raw[2][0][2]) + b"\x0b")
    remaining = []
    rest = wasm.sequence(tail, lambda _: None, idle=remaining, loop=True)
    tail.done()
    assert len(remaining) == 1

    # Extend precisely the fallback loop. The other refresh is guarded
    # by the untaken successor write and is never executed on this path.
    def extend(code):
        old = pm.show(head)
        assert code.count(old) == 1
        return code.replace(old, pm.body(guard[:5], rest))

    idle.code = extend(pm.show(tree))
    extra = f"""
{idle.declaration(f'{i}idle')}

def angle_idle() -> W.Code:
  callee{i}idle()
"""
    parts = {"unused": above[13:], "current": scan[4:36], "loop": scan[36:]}
    for part, steps in parts.items():
        code = pm.body(steps, "W.End{}").replace("Target.", "")
        if part == "loop":
            code = extend(code)
        extra += f"\ndef angle_{part}() -> W.Code:\n  {code}\n"
    return extra


def quoted(module, i, parse, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127]), b"") and entry["local_groups"] == [[5, "i32"], [6, "i64"]]
    images = wasm.Static(set(), set(), views=set())
    body = linked(reader, bodies, images=images)
    assert body.calls.count([parse, 3]) == 1 and images.views == {(36680, len(MESSAGE))}
    image = module.image(*next(iter(images.views)))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    outer, = pm.sequence(pm.parse(body.code))
    top = block(outer, 6)
    assert top[-1][0] == "W.Call"
    first = block(top[0], 9)
    accept = block(first[4], 7)
    miss = block(accept[0], 10)
    consume = block(accept[1], 34)
    cases = block(consume[30], 2)
    update = block(cases[0], 77)
    recheck = block(update[75], 17)
    again = block(recheck[16], 66)
    retry_gate = block(again[37], 37)
    (loop, (head,)), = block(retry_gate[36], 1)
    turn = pm.sequence(head)
    assert loop == "W.Loop" and len(turn) == 37
    fallback = block(cases[1], 66)
    gate = block(fallback[37], 37)
    second = block(top[1], 23)
    pieces = {"bind": first[:4], "compare": miss, "accept": accept[1:], "decision": first[5:],
              "split": second[:7], "store": second[7:], "arguments": top[2:-1],
              "next": consume[:30], "limit": update[:13], "move": update[13:28], "load": update[28:75],
              "invalid": recheck[:14], "retry": recheck[14:], "hit": update[76:], "refresh": cases[1:],
              "return": consume[31:], "yes": accept[2:],
              "snap": fallback[:37], "eof": gate[:4], "scan": gate[4:], "publish": fallback[38:],
              "alias": recheck[14:16], "resnap": again[:37], "reload": retry_gate[4:36], "turn": turn,
              "valid": turn[:5], "bound": turn[5:11], "step": turn[11:18], "read": turn[18:36],
              "save": again[38:]}
    extra = idle_declaration(module, i, parse, bodies, linked, images.views, body)
    extra += f"""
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
    accepted = reached(proof, ["DiagnosticAccept_3a_accepted"])
    assert split <= accepted
    assert {"DiagnosticAccept_3a_" + k for k in ("split", "source", "compared", "advanced", "bounded", "loaded",
                                                  "tested__byte", "checked", "returned", "decided")} <= accepted
    assert {"KindSource_3a_inputs", "KindSource_3a_tree", "Target_3a_angle__code"} <= accepted
    assert {"Target_3a_angle__" + k for k in ("next", "limit", "move", "load", "invalid", "retry", "hit",
                                               "refresh", "return", "yes")} <= accepted
    terminal = reached(proof, ["DiagnosticRefresh_3a_accepted"])
    assert split <= terminal
    assert {"DiagnosticRefresh_3a_" + k for k in ("split", "missed", "saved", "tested", "skipped",
                                                   "published", "refreshed", "returned")} <= terminal
    assert {"DiagnosticAccept_3a_" + k for k in ("split", "source", "compared", "advanced", "bounded",
                                                  "finish", "leave", "closed")} <= terminal
    assert {"Target_3a_angle__" + k for k in ("snap", "eof", "scan", "publish")} <= terminal
    trapped = reached(proof, ["DiagnosticAdvanceTrap_3a_trapped"])
    assert split <= trapped
    assert {"DiagnosticAdvanceTrap_3a_" + k for k in ("moved", "tested", "failed", "update", "next",
                                                       "taken", "prefix")} <= trapped
    assert {"DiagnosticAccept_3a_" + k for k in ("split", "source", "compared", "advanced", "bounded",
                                                  "within")} <= trapped
    assert {"Target_3a_angle__" + k for k in ("move", "load")} <= trapped
    # Both quotations must encode this exact instruction span and
    # refer to the same parser and resolver. Each raw fragment must
    # end before its own block delimiter. The two fragments occur
    # once in the whole caller and once in their checked pieces.
    other = {}
    kernel.audit_encoding(book, raw, caller, f"{index}idle", other)
    assert other[index][1] == functions[index][1]
    raw_counts = {f"Target_3a_callee{index}idle": 2, "Target_3a_angle__unused": 1, "Target_3a_angle__loop": 1}
    for key, count in raw_counts.items():
        assert kernel.audit_quotes(proof[key]) == count
    assert kernel.audit_quotes(book) == sum(raw_counts.values())
    last = reached(proof, ["DiagnosticLast_3a_accepted"])
    assert raw_counts.keys() <= last
    assert {"DiagnosticLast_3a_" + k for k in ("split", "current", "tested", "exited", "published",
                                                "entered", "visited", "refreshed", "returned", "taken")} <= last
    assert {"DiagnosticRefresh_3a_" + k for k in ("saved", "tested", "limit")} <= last
    assert {"DiagnosticAccept_3a_" + k for k in ("source", "compared", "advanced")} <= last
    assert {"Target_3a_angle__" + k for k in ("idle", "current", "loop", "unused", "snap", "publish")} <= last
    assert {"KindSource_3a_inputs", "KindSource_3a_tree", f"Target_3a_callee{parse}", "Target_3a_parser"} <= last
    missing = reached(proof, ["DiagnosticLastTrap_3a_trapped"])
    assert raw_counts.keys() <= missing
    assert {"DiagnosticLastTrap_3a_" + k for k in ("failed", "stopped", "refreshed", "consumed", "reached")} <= missing
    assert {"DiagnosticLast_3a_" + k for k in ("split", "current", "entered")} <= missing
    assert {"DiagnosticLast_3a_" + k for k in ("tested", "published")}.isdisjoint(missing)
    assert {"DiagnosticRefresh_3a_saved", "DiagnosticRefresh_3a_limit", "DiagnosticAccept_3a_advanced",
            "DiagnosticAccept_3a_source", "Target_3a_angle__idle", "Target_3a_angle__current", "Wasm_3a_exec"} <= missing
    retried = reached(proof, ["DiagnosticRetry_3a_accepted"])
    assert not raw_counts.keys() & retried
    assert {f"Target_3a_callee{index}", f"Target_3a_callee{parse}", "Target_3a_parser",
            "KindSource_3a_inputs", "KindSource_3a_tree"} <= retried
    assert {"Wasm_3a_" + k for k in ("exec", "budgeted", "loop__copies", "single__edge", "rewind", "unroll")} <= retried
    assert {"DiagnosticRetry_3a_" + k for k in ("split", "edge", "walk", "continued", "stop", "tested",
                                                "compared", "checked", "read", "started", "reloaded",
                                                "saved", "kept", "original", "returned", "taken")} <= retried
    assert {"DiagnosticAccept_3a_" + k for k in ("source", "compared", "advanced", "within", "stored",
                                                  "tested__byte")} <= retried
    assert {"Target_3a_angle__" + k for k in ("code", "alias", "resnap", "eof", "reload", "turn", "valid",
                                               "bound", "step", "read", "save", "return")} <= retried
    short = reached(proof, ["DiagnosticReloadTrap_3a_trapped"])
    assert not raw_counts.keys() & short
    assert {"DiagnosticReloadTrap_3a_" + k for k in ("short", "failed", "walk", "visited", "stopped",
                                                     "advanced", "consumed", "reached")} <= short
    assert {"DiagnosticRetry_3a_" + k for k in ("split", "edge", "continued", "tested", "compared", "checked",
                                                "started", "reloaded", "read")} <= short
    assert {"DiagnosticRetry_3a_" + k for k in ("saved", "stop", "original")}.isdisjoint(short)
    assert {"DiagnosticAccept_3a_stored", "Wasm_3a_budgeted", "Wasm_3a_exec", "Target_3a_angle__code",
            "Target_3a_angle__step", "Target_3a_angle__read", f"Target_3a_callee{index}"} <= short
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
                         (138, 37, 32), (148, 0, 1), (166, 1, 2), (185, 16, 8), (200, 0x59, 0x5a),
                         (212, 8, 16), (222, 10, 7), (246, 32, 37), (264, 24, 16), (288, 0x5a, 0x56),
                         (314, 30, 31), (373, 0x52, 0x51), (375, 0, 1), (377, 3, 4), (391, 16, 8),
                         (417, 24, 16), (443, 8, 16), (471, 12, 10), (474, 0x59, 0x55), (484, 0x5a, 0x56),
                         (510, 30, 31), (553, 0x52, 0x51), (555, 1, 0), (559, 1, 2), (563, 0x59, 0x55), (565, 1, 0),
                         (569, 1, 2), (572, 12, 10), (574, 11, 10), (575, 0x5a, 0x56), (591, 5, 4), (600, 30, 31),
                         (620, 5, 4), (622, 0, 1), (645, 12, 10), (669, 32, 37), (686, 5, 4), (693, 1, 0),
                         (706, 16, 8), (732, 24, 16), (758, 8, 16), (776, 0, 1), (789, 0x59, 0x55),
                         (791, 0, 1), (793, 12, 10), (799, 0x5a, 0x56), (825, 30, 31),
                         (868, 0x52, 0x51), (870, 1, 0), (874, 1, 2), (878, 0x59, 0x55), (880, 1, 0),
                         (884, 1, 2), (915, 30, 31), (937, 0, 1), (960, 12, 10), (984, 32, 37), (1008, 7, 10),
                         (1018, 1, 0), (1025, 2, 3), (1028, 0, 1), (1051, 37, 32), (1085, 32, 37),
                         (1109, 44, 40), (1110, 0x52, 0x51), (1122, 37, 32), (1132, 1, 0),
                         (1148, 1, 0), (1151, 0, 1), (1153, 1, 0), (1155, 0xc8, 0xc9),
                         (1159, 0xe0, 0xd0), (1162, 0xce, 0xcf)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        for variant in (index, f"{index}idle"):
            try:
                kernel.audit_encoding(book, changed, caller, variant)
            except ValueError as exc:
                assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
            else:
                raise AssertionError(f"accepted edited parse_angle_end at {at} in {variant}")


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

    # Invoke the same proofs over changed executable pieces. In
    # particular, a different parse_next return value is observable
    # in local 8 even though parse_accept drops the returned token.
    prefix = "DiagnosticAccept_3a_"
    edits = [("advanced", "next", number("Small32", 37), number("Small32", 32)),
             ("advanced", "next", ".Wasm_3a_False32", ".Wasm_3a_True32"),
             ("advanced", "next", number("Const64", 1), number("Const64", 2)),
             ("bounded", "limit", ".Wasm_3a_GeS64", ".Wasm_3a_Ge64"),
             ("loaded", "move", number("Get", 10), number("Get", 7)),
             ("loaded", "load", number("Small32", 30), number("Small32", 31)),
             ("loaded", "load", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
             ("tested__byte", "invalid", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64"),
             ("checked", "hit", number("Br", 1), number("Br", 0)),
             ("returned", "return", number("Get", 7), number("Get", 10)),
             ("split", "yes", ".Wasm_3a_True32", ".Wasm_3a_False32"),
             ("decided", "decision", number("Br", 1), number("Br", 0))]
    baseline(prefix + "accepted")
    for law, part, old, new in edits:
        piece = "Target_3a_angle__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
    # The split pins the true instruction to the bytes of parse_accept.
    # Keep both quotes unchanged and independently demand the wrong
    # value in local 2 after that arm.
    piece = prefix + "success"
    assert proof[piece].count("(.True, ())") == 1
    reject(prefix + "taken", piece, proof[piece].replace("(.True, ())", "(.False, ())"), "false acceptance")

    prefix = "DiagnosticRefresh_3a_"
    baseline(prefix + "accepted")
    for law, part, old, new in (("saved", "snap", ".Wasm_3a_False32", ".Wasm_3a_True32"),
                                ("saved", "snap", number("Small32", 16), number("Small32", 8)),
                                ("tested", "eof", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
                                ("tested", "eof", number("BrIf", 0), number("BrIf", 1)),
                                ("published", "publish", number("Get", 12), number("Get", 10)),
                                ("published", "publish", number("Small32", 32), number("Small32", 37))):
        piece = "Target_3a_angle__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
    # The successor comparison alone cannot establish that the old
    # position is out of range. Keep the executable guards unchanged.
    piece = prefix + "expired"
    assert proof[piece].count("DiagnosticParser_3a_position") == 1
    assert "DiagnosticAccept_3a_index" in reached(proof, [prefix + "tested"])
    wrong = proof[piece].replace("DiagnosticParser_3a_position", "DiagnosticAccept_3a_index")
    reject(prefix + "tested", piece, wrong, "refresh tested the successor twice")

    prefix = "DiagnosticAdvanceTrap_3a_"
    baseline(prefix + "trapped")
    for law, part, old, new in (("moved", "move", number("Get", 10), number("Get", 7)),
                                ("tested", "load", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                                ("tested", "load", ".Wasm_3a_Ge64", ".Wasm_3a_GeS64")):
        piece = "Target_3a_angle__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
    # A trap carries no state. Independently require the successful
    # prefix to have kept the old index, leaving the store untouched.
    piece = prefix + "state"
    claim = "(DiagnosticAccept_3a_at +x0)"
    assert proof[piece].count(claim) == 1
    reject(prefix + "moved", piece, proof[piece].replace(claim, "x0"), "advance skipped its index store")

    prefix = "DiagnosticLast_3a_"
    baseline(prefix + "accepted")
    for law, part, old, new in (("current", "current", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                                ("current", "current", number("Small32", 30), number("Small32", 31)),
                                ("tested", "loop", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64"),
                                ("tested", "loop", number("Const64", 1), number("Const64", 2)),
                                ("tested", "loop", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
                                ("published", "publish", number("Get", 4), number("Get", 5))):
        piece = "Target_3a_angle__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
    # A valid but different local in the unexecuted suffix must still
    # fail the split against the complete alternate quotation.
    piece = "Target_3a_angle__loop"
    guard = "(.Wasm_3a_Unentered, ((.Con, (" + kernel.nat(32) + ", ((.Con, ("
    assert proof[piece].count(guard + kernel.nat(12)) == 1
    edited = proof[piece].replace(guard + kernel.nat(12), guard + kernel.nat(10))
    assert kernel.audit_quotes(edited) == 1
    reject(prefix + "split", piece, edited, "different local in the idle loop suffix")

    # A raw end at the start of the fragment could conceal executed
    # instructions. The independent boundary audit must reject it.
    malformed = proof[piece].replace(guard, guard.replace(kernel.nat(32), kernel.nat(11)))
    try:
        kernel.audit_quotes(malformed)
    except ValueError as exc:
        assert str(exc) == "a raw instruction quote leaves its block"
    else:
        raise AssertionError("accepted an early loop delimiter")

    # The retry proof uses exactly the unrolled complete quotation.
    # Check the final backedge against its fall-through and the split
    # against the full body as well as running each changed fragment.
    prefix = "DiagnosticRetry_3a_"
    baseline(prefix + "accepted")
    for law, part, old, new in (("split", "alias", number("Get", 3), number("Get", 4)),
                                ("started", "resnap", number("Small32", 16), number("Small32", 8)),
                                ("reloaded", "reload", number("Small32", 30), number("Small32", 31)),
                                ("tested", "valid", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64"),
                                ("tested", "valid", number("BrIf", 1), number("BrIf", 0)),
                                ("compared", "bound", number("Const64", 1), number("Const64", 2)),
                                ("compared", "bound", ".Wasm_3a_GeS64", ".Wasm_3a_Ge64"),
                                ("checked", "step", number("Const64", 1), number("Const64", 2)),
                                ("checked", "step", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                                ("read", "read", number("Small32", 30), number("Small32", 31)),
                                ("edge", "turn", number("Br", 0), number("Br", 1)),
                                ("saved", "save", number("Get", 12), number("Get", 10)),
                                ("saved", "save", number("Get", 5), number("Get", 4)),
                                ("original", "return", number("Get", 7), number("Get", 10))):
        piece = "Target_3a_angle__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)

    # Keep the optimized guard and outcome fixed. A readable next
    # row cannot justify aborting the current iteration.
    prefix = "DiagnosticReloadTrap_3a_"
    baseline(prefix + "trapped")
    goal = prefix + "failed"
    outside = "DiagnosticParser_3a_outside"
    inside = "DiagnosticParser_3a_inside"
    dependencies = reached(proof, [goal])
    assert inside in dependencies
    piece, = [k for k in dependencies if k.startswith(prefix + "short") and outside in proof[k]]
    reject(goal, piece, proof[piece].replace(outside, inside), "wrong reload bound")

    # Here the check is on the old row. Neither the physical index
    # nor the signed entry test can be replaced by its successor.
    prefix = "DiagnosticLastTrap_3a_"
    baseline(prefix + "trapped")
    piece = prefix + "bad"
    goal = prefix + "consumed"
    old = "(DiagnosticParser_3a_outside +x0)"
    following = "(Nat.is__ge (DiagnosticAccept_3a_index x0) (Semantics_3a_rows (DiagnosticParser_3a_rows x0)))"
    assert proof[piece].count(old) == 1
    assert "DiagnosticAccept_3a_index" in reached(proof, [goal])
    reject(goal, piece, proof[piece].replace(old, following), "checked the successor at refresh entry")
    current = "DiagnosticRefresh_3a_expired"
    assert proof[piece].count(current) == 1
    reject(goal, piece, proof[piece].replace(current, "DiagnosticAccept_3a_past"),
           "signed test used the successor twice")
