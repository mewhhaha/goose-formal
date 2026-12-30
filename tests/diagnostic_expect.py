"""Check the old-token snapshot and diagnostic handoff of parse_expect."""
from changes import reached
from diagnostic_angle import block
from diagnostic_call import RESOLVER, altered, expect
import proof_machine as pm
from trusted import kernel, wasm


def source(printer, root, accept, parse):
    # The angle checks validate this same parse_accept, parse_kind and
    # parse_next. This caller supplies the requested kind dynamically.
    nodes, chain, symbols = printer.nodes, printer.chain, printer.symbols
    fn = nodes[root]
    result = nodes[fn["left"]]
    expect(fn["kind"] == 3 and printer.text(fn) == "parse_expect" and symbols[fn["symbol"]]["node"] == root
           and result["kind"] == 38 and result["type_id"] == 5, "wrong parser expectation")
    params = chain(fn["first"])
    expect(all(p["kind"] == 4 for p in params)
           and [printer.text(p) for p in params] == ["p", "c", "kind", "message"]
           and [printer.type(p["type_id"]) for p in params] == ["&Program", "&ParseCursor", "i64", "[]u8#1"],
           "wrong expectation parameters")
    program, cursor, kind, message = params

    def binding(use, var):
        expect(use["kind"] == 17 and use["symbol"] == var["symbol"] and use["type_id"] == var["type_id"]
               and symbols[var["symbol"]]["node"] == var["id"] and symbols[var["symbol"]]["owner"] == root
               and symbols[var["symbol"]]["type_id"] == var["type_id"], "wrong expectation operand")

    def call(expr, target, result, args):
        callee = nodes[expr["left"]]
        expect(expr["kind"] == 20 and expr["type_id"] == result and callee["kind"] == 17
               and expr["symbol"] == callee["symbol"] == nodes[target]["symbol"]
               and symbols[expr["symbol"]]["node"] == target
               and printer.text(callee) == printer.text(nodes[target]), "wrong expectation callee")
        uses = chain(expr["first"])
        formal = chain(nodes[target]["first"])
        expect(len(uses) == len(args) and [p["type_id"] for p in formal] == [p["type_id"] for p in args],
               "wrong expectation call signature")
        for use, arg in zip(uses, args):
            binding(use, arg)
        return uses

    body = nodes[fn["right"]]
    expect(body["kind"] == 11, "wrong expectation block")
    token, branch, done = chain(body["first"])
    layout = printer.types[printer.types[cursor["type_id"]]["element"]]
    fields = chain(layout["first"])
    at = fields[1]
    read = nodes[token["right"]]
    ref = nodes[read["left"]]
    expect(token["kind"] == 10 and token["flags"] == 256 and layout["size"] == 86
           and at["kind"] == 6 and printer.text(at) == "at" and at["integer"] == 8
           and read["kind"] == 21 and read["symbol"] == at["id"]
           and token["type_id"] == read["type_id"] == at["type_id"] == 5
           and ref["kind"] == 18 and ref["integer"] == 23 and ref["type_id"] == layout["id"],
           "expected snapshot of c.at")
    owner = nodes[ref["left"]]
    binding(owner, cursor)
    test, arm = nodes[branch["left"]], nodes[branch["right"]]
    expect(branch["kind"] == 27 and branch["third"] == -1 and arm["kind"] == 11
           and test["kind"] == 18 and test["integer"] == 47 and test["type_id"] == 1,
           "expected negated accept")
    check = nodes[test["left"]]
    a, b = call(check, accept, 1, (cursor, kind))
    send, = chain(arm["first"])
    p, c, msg = call(send, parse, 0, (program, cursor, message))
    expect(done["kind"] == 33 and done["symbol"] == fn["symbol"], "wrong caller return")
    old, = chain(done["first"])
    binding(old, token)
    return [(symbols[fn["symbol"]], "node", parse), (chain(nodes[accept]["first"])[1], "type_id", 1),
            (symbols[kind["symbol"]], "owner", accept), (symbols[token["symbol"]], "owner", parse),
            (result, "type_id", 1), (token, "flags", 0), (at, "integer", 16),
            (read, "symbol", fields[2]["id"]), (owner, "symbol", program["symbol"]),
            (branch, "third", arm["id"]), (test, "integer", 23), (check, "symbol", send["symbol"]),
            (a, "symbol", program["symbol"]), (b, "symbol", token["symbol"]),
            (send, "symbol", check["symbol"]), (p, "symbol", cursor["symbol"]),
            (c, "symbol", program["symbol"]), (msg, "symbol", kind["symbol"]),
            (done, "symbol", -1), (old, "symbol", kind["symbol"])]


def origin(printer, root, accept, parse):
    for row, key, wrong in source(printer, root, accept, parse):
        with altered(row, key, wrong):
            try:
                source(printer, root, accept, parse)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited parse_expect at {row['id']}.{key}")


def quoted(module, i, parse, bodies, linked):
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126]), bytes([126]))
    assert entry["local_groups"] == [[7, "i64"], [5, "i32"]]
    body = linked(reader, bodies)
    assert body.calls.count([parse, 3]) == 1
    outer = pm.sequence(pm.parse(body.code))
    assert len(outer) == 2
    top = block(outer[0], 15)
    guard = block(top[11], 11)
    assert guard[-1][0] == "W.Call"
    accept = block(guard[4], 7)
    consume = block(accept[1], 34)
    cases = block(consume[30], 2)
    update = block(cases[0], 77)
    recheck = block(update[75], 17)
    again = block(recheck[16], 66)
    reload = block(again[37], 37)
    (label, (body_steps,)), = block(reload[36], 1)
    retry = pm.sequence(body_steps)
    assert label == "W.Loop" and len(retry) == 37
    fallback = block(cases[1], 66)
    gate = block(fallback[37], 37)
    (loop, (head,)), = block(gate[36], 1)
    turn = pm.sequence(head)
    assert loop == "W.Loop" and len(turn) == 37
    assert reload[:4] == gate[:4]
    pieces = {"save": top[:11], "bind": guard[:4], "compare": block(accept[0], 10),
              "accept": accept[1:], "arguments": guard[5:-1], "return": top[12:], "result": outer[1:],
              "next": consume[:30], "limit": update[:13], "move": update[13:28], "load": update[28:75],
              "invalid": recheck[:14], "retry": recheck[14:], "hit": update[76:], "refresh": cases[1:],
              "old": consume[31:], "yes": accept[2:],
              "alias": recheck[14:16], "resnap": again[:37], "reload": reload[4:36], "turn": retry,
              "valid": retry[:5], "bound": retry[5:11], "step": retry[11:18], "read": retry[18:36],
              "store": again[38:],
              "snap": fallback[:37], "eof": gate[:4], "current": gate[4:36], "loop": gate[36:],
              "exit": turn[:11], "tail": turn[11:], "publish": fallback[38:]}
    extra = f"""
{body.declaration(i)}

def expect_code() -> W.Code:
  callee{i}()

def expect_target() -> W.Immediate:
  {wasm.groups(parse)}
"""
    for part, steps in pieces.items():
        code = pm.body(steps, "W.End{}").replace("Target.", "")
        extra += f"\ndef expect_{part}() -> W.Code:\n  {code}\n"
    return extra, entry


def audit(proof, book, raw, entry):
    caller = entry["expectation"]
    index = caller["function_index"]
    parse = entry["parser_caller"]["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, index, functions)
    assert functions[index][1] == {("callee", RESOLVER), ("callee", parse)}
    split = reached(proof, ["DiagnosticExpect_3a_split"])
    assert {f"Target_3a_callee{index}", f"Target_3a_callee{parse}", "Target_3a_parser",
            "Target_3a_expect__target", "Target_3a_expect__code"} <= split
    assert {"Target_3a_expect__" + key for key in ("save", "bind", "compare", "accept",
                                                    "arguments", "return", "result")} <= split
    common = {"DiagnosticExpect_3a_" + name for name in (
        "saved", "bound__args", "compared", "source", "different", "missed", "forwarded", "passed", "supplied")}
    common.update({"KindSource_3a_tree", "KindSource_3a_inputs", "DiagnosticAngleLink_3a_handoff",
                   "Target_3a_expect__accept", "Wasm_3a_exec"})
    whole = reached(proof, ["DiagnosticExpect_3a_early"])
    assert split <= whole
    assert {"DiagnosticExpect_3a_" + key for key in ("begun", "saved", "bound__args", "compared", "missed",
                                                      "source", "different", "forwarded", "ready", "silent",
                                                      "checked")} <= whole
    assert {"Wasm_3a_exec", "Wasm_3a_invoke", "Wasm_3a_resume", "KindSource_3a_tree", "KindSource_3a_inputs"} <= whole
    assert {"DiagnosticAngleLink_3a_handoff", "DiagnosticParser_3a_parse"}.isdisjoint(whole)
    assert common | {"DiagnosticParser_3a_denied"} <= reached(proof, ["DiagnosticExpect_3a_trapped"])
    assert common | {"DiagnosticParser_3a_agreed", "DiagnosticExpect_3a_returned", "Wasm_3a_resume",
                     "Target_3a_expect__return", "Target_3a_expect__result"
                     } <= reached(proof, ["DiagnosticExpect_3a_suppressed"])
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        required = {"DiagnosticParserLink_3a_" + law, "DiagnosticCall_3a_passed",
                    "DiagnosticExpectLink_3a_connected", "Record_3a_recorded"}
        assert common | required <= reached(proof, ["DiagnosticExpectLink_3a_" + law])

    assert {"DiagnosticReturn_3a_stopped", "DiagnosticReturn_3a_wrong__frame"} <= proof.keys()
    resumed = reached(proof, ["DiagnosticReturn_3a_resumed"])
    assert common | {"DiagnosticExpectLink_3a_recorded", "DiagnosticReturn_3a_complete",
                     "DiagnosticReturn_3a_total", "DiagnosticReturn_3a_released", "DiagnosticReturn_3a_closed",
                     "DiagnosticParser_3a_passed", "Record_3a_recorded", "Record_3a_quit", "Write_3a_ended",
                     "Target_3a_drop__channel", "Target_3a_restore", "CallerTarget_3a_close",
                     "Target_3a_parser__return", "Target_3a_expect__return", "Target_3a_expect__result",
                     "Wasm_3a_resume"} <= resumed

    accepted = reached(proof, ["DiagnosticMatch_3a_accepted"])
    assert split <= accepted
    assert {"DiagnosticMatch_3a_" + name for name in (
        "equal", "compared", "split", "advanced", "bounded", "loaded", "tested",
        "within", "stored", "fresh", "checked", "returned", "taken", "guard", "finish")} <= accepted
    assert {"DiagnosticExpect_3a_" + name for name in (
        "begun", "saved", "bound__args", "compared", "source")} <= accepted
    assert {"DiagnosticAccept_3a_fast", "DiagnosticAccept_3a_updated", "KindSource_3a_tree",
            "KindSource_3a_inputs", "Wasm_3a_exec"} <= accepted
    assert {"Target_3a_expect__" + key for key in ("next", "limit", "move", "load", "invalid",
                                                   "retry", "hit", "refresh", "old", "yes")} <= accepted
    assert {"DiagnosticExpect_3a_missed", "DiagnosticExpect_3a_forwarded",
            "DiagnosticParser_3a_parse"}.isdisjoint(accepted)

    edge = "DiagnosticExpectEdges_3a_"
    refresh = "DiagnosticExpectRefresh_3a_"
    consume = {"DiagnosticExpect_3a_saved", "DiagnosticMatch_3a_compared", "DiagnosticMatch_3a_advanced",
               "Target_3a_expect__code", f"Target_3a_callee{index}", "Wasm_3a_exec", "KindSource_3a_tree"}
    for goal in (edge + "denied", refresh + "eof", refresh + "missing", refresh + "last"):
        used = reached(proof, [goal])
        assert consume <= used
        assert {"DiagnosticExpect_3a_missed", "DiagnosticExpect_3a_forwarded",
                "DiagnosticParser_3a_parse"}.isdisjoint(used)
        if goal in (edge + "denied", refresh + "missing"):
            assert {edge + "stopped", edge + "trapped"} <= used
            assert {edge + "first", edge + "second", refresh + "zero", refresh + "stored"}.isdisjoint(used)
        else:
            assert {edge + name for name in ("completed", "returned", "first", "second", "skipped")} <= used
        if goal == edge + "denied":
            assert {edge + name for name in ("split", "failed__update", "written", "tested", "failed")} <= used
            continue
        assert {refresh + name for name in ("refreshed", "limit", "saved", "tested")} <= used
        if goal == refresh + "last":
            assert {refresh + name for name in ("quoted", "current", "exits", "visited", "stored")} <= used
            assert {"Wasm_3a_budgeted", "Wasm_3a_rewind", "Target_3a_expect__exit", "Target_3a_expect__tail"} <= used
        else:
            assert {refresh + "split", "Target_3a_expect__loop"} <= used
            if goal == refresh + "eof":
                assert {refresh + "skipped", refresh + "zero"} <= used
                assert refresh + "current" not in used
            else:
                assert {refresh + "absent", refresh + "current"} <= used

    retry = "DiagnosticExpectRetry_3a_"
    short = "DiagnosticExpectShort_3a_"
    normal = reached(proof, [retry + "accepted"])
    failed = reached(proof, [short + "trapped"])
    for used in (normal, failed):
        assert consume | {f"Target_3a_callee{parse}", "KindSource_3a_inputs"} <= used
        assert {"Wasm_3a_" + name for name in ("budgeted", "loop__copies", "single__edge", "rewind", "unroll")} <= used
        assert {"Target_3a_expect__" + name for name in ("alias", "resnap", "eof", "reload", "turn", "valid",
                                                         "bound", "step", "read", "store")} <= used
        assert {retry + name for name in ("split", "edge", "advanced", "refreshed", "visited", "started",
                                          "reloaded", "ready", "continued", "tested", "compared", "checked",
                                          "read", "moved")} <= used
        assert {"DiagnosticMatch_3a_" + name for name in ("within", "stored", "tested")} <= used
        assert {"DiagnosticExpect_3a_missed", "DiagnosticExpect_3a_forwarded",
                "DiagnosticParser_3a_parse"}.isdisjoint(used)
    assert {retry + name for name in ("walk", "normal", "stop", "saved", "kept", "retained")} <= normal
    assert {edge + name for name in ("completed", "first", "second")} <= normal
    assert {"DiagnosticRetry_3a_scan", "DiagnosticRetry_3a_retry"} <= normal
    assert {short + "walk", short + "failed", "DiagnosticReloadTrap_3a_short",
            "DiagnosticReloadTrap_3a_bad", edge + "trapped", edge + "stopped"} <= failed
    assert {retry + "saved", retry + "stop", retry + "retained", edge + "first", edge + "second"}.isdisjoint(failed)

    stop = "DiagnosticExpectStop_3a_"
    quiet = reached(proof, [stop + "linked"])
    invalid = reached(proof, [stop + "denied"])
    for used in (quiet, invalid):
        assert split <= used
        assert {stop + name for name in ("split", "marked", "tested", "checked", "entered", "done",
                                         "resumed", "called", "finished")} <= used
        assert {"Target_3a_parser__" + piece for piece in ("mark", "tentative", "fatal", "stop",
                                                          "forward", "return")} <= used
        assert {"Wasm_3a_invoke", "Wasm_3a_enter", "Wasm_3a_resume", "Wasm_3a_exec",
                "DiagnosticExpect_3a_missed", "DiagnosticExpect_3a_forwarded"} <= used
        assert {"DiagnosticMatch_3a_advanced", "DiagnosticExpect_3a_early"}.isdisjoint(used)
    assert {stop + name for name in ("valid", "skipped", "exit", "suppressed", "returned", "permitted", "silent")} <= quiet
    assert {"DiagnosticExpect_3a_suppressed", "DiagnosticParser_3a_agreed",
            "DiagnosticParser_3a_source__decision"} <= quiet
    assert {stop + "missing", stop + "failed", stop + "trapped", "DiagnosticExpect_3a_trapped",
            "DiagnosticParser_3a_denied"} <= invalid
    assert {stop + "returned", stop + "valid", stop + "silent"}.isdisjoint(invalid)

    start = caller["instruction_offset"]
    for at, old, new in ((3, 1, 0), (11, 8, 16), (27, 7, 8), (31, 1, 0), (35, 2, 3),
                         (59, 37, 32), (78, 40, 44), (93, 32, 37), (117, 8, 7),
                         (118, 0x51, 0x52), (120, 0, 1), (126, 1, 0), (131, 12, 13),
                         (165, 37, 32), (175, 0, 1), (193, 1, 2), (227, 0x59, 0x5a), (249, 8, 5),
                         (315, 0x5a, 0x56), (341, 30, 31), (400, 0x52, 0x51),
                         (404, 12, 13), (418, 16, 8), (444, 24, 16), (470, 8, 16), (488, 0, 1),
                         (501, 0x59, 0x55), (503, 0, 1), (511, 0x5a, 0x56), (537, 30, 31),
                         (562, 15, 13), (580, 0x52, 0x51), (582, 1, 0), (586, 1, 2), (590, 0x59, 0x55),
                         (592, 1, 0), (596, 1, 2), (599, 10, 7), (602, 0x5a, 0x56), (627, 30, 31),
                         (649, 0, 1), (672, 10, 8), (696, 32, 37), (713, 14, 13), (720, 1, 0),
                         (733, 16, 8), (759, 24, 16), (785, 8, 16), (803, 0, 1),
                         (816, 0x59, 0x55), (818, 0, 1), (820, 10, 8), (826, 0x5a, 0x56),
                         (852, 30, 31), (895, 0x52, 0x51), (897, 1, 0), (901, 1, 2),
                         (905, 0x59, 0x55), (907, 1, 0), (911, 1, 2), (942, 30, 31), (964, 0, 1),
                         (987, 10, 8), (1011, 32, 37), (1028, 13, 14),
                         (1035, 5, 8), (1045, 1, 0), (1052, 11, 8),
                         (1054, 0, 1), (1056, 0, 1), (1058, 1, 0), (1060, 3, 2),
                         (1062, 0xce, 0xcf), (1066, 7, 8), (1068, 4, 8), (1073, 4, 8)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, caller, index)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited parse_expect at {at}")


def reject_returns(proof, baseline, reject):
    # Recheck the execution law, independently of the shape checks on
    # the epilogue. Both changes select an i32 local with a frame offset.
    goal = "DiagnosticReturn_3a_released"
    baseline(goal)
    for name, old in (("drop__channel", 18), ("restore", 13)):
        piece = "Target_3a_" + name
        head = "(.Wasm_3a_Get, ("
        before, after = head + kernel.nat(old) + ",", head + kernel.nat(17) + ","
        assert proof[piece].count(before) == 1
        reject(goal, piece, proof[piece].replace(before, after), "bad saved " + name)


def reject_steps(proof, baseline, reject, parse):
    changes = (("saved", "save", "Set", 7, 8),
               ("bound_args", "bind", "Get", 2, 3),
               ("compared", "compare", "Small32", 37, 32),
               ("compared", "compare", "Const64", 40, 44),
               ("compared", "compare", "Get", 8, 7),
               ("forwarded", "arguments", "Get", 11, 8),
               ("forwarded", "arguments", "Get", 1, 0),
               ("forwarded", "arguments", "Get", 3, 2),
               ("returned", "return", "Get", 7, 8),
               ("returned", "result", "Get", 4, 8))

    def goal(law):
        return "DiagnosticExpect_3a_" + law.replace("_", "__")

    baseline(*(goal(law) for law in sorted({law for law, *_ in changes})))
    for law, part, op, old, new in changes:
        piece = "Target_3a_expect__" + part
        head = f"(.Wasm_3a_{op}, ("
        before, after = head + kernel.nat(old) + ",", head + kernel.nat(new) + ","
        assert proof[piece].count(before) == 1
        reject(goal(law), piece, proof[piece].replace(before, after), law)

    # Change the linked parse_error body itself. The complete caller
    # must keep the original store to failed even on a tentative parse.
    baseline(goal("early"))
    piece = f"Target_3a_callee{parse}"
    head = "(.Wasm_3a_Small32, ("
    old = head + kernel.nat(73) + ","
    assert proof[piece].count(old) == 1
    reject(goal("silent"), piece, proof[piece].replace(old, head + kernel.nat(72) + ","), "wrong failed flag")

    # The caller returns its own saved value in local 7, even after
    # parse_next computed the successor in local 8.
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticMatch_3a_"
    baseline(prefix + "accepted")
    for law, part, old, new in (("advanced", "next", number("Small32", 37), number("Small32", 32)),
                                ("advanced", "next", ".Wasm_3a_False32", ".Wasm_3a_True32"),
                                ("advanced", "next", number("Const64", 1), number("Const64", 2)),
                                ("bounded", "limit", ".Wasm_3a_GeS64", ".Wasm_3a_Ge64"),
                                ("loaded", "move", number("Get", 8), number("Get", 5)),
                                ("loaded", "load", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
                                ("loaded", "load", number("Small32", 30), number("Small32", 31)),
                                ("tested", "invalid", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64"),
                                ("checked", "hit", number("Br", 1), number("Br", 0)),
                                ("returned", "old", number("Get", 5), number("Get", 8)),
                                ("split", "yes", ".Wasm_3a_True32", ".Wasm_3a_False32"),
                                ("guard", "arguments", number("BrIf", 0), number("BrIf", 1)),
                                ("finish", "return", number("Get", 7), number("Get", 8))):
        piece = "Target_3a_expect__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(prefix + law, piece, proof[piece].replace(old, new), law)
    # Also try a false postcondition with the complete quotation intact.
    piece = prefix + "success"
    assert proof[piece].count("(.True, ())") == 1
    reject(prefix + "taken", piece, proof[piece].replace("(.True, ())", "(.False, ())"), "false acceptance")

    edge = "DiagnosticExpectEdges_3a_"
    refresh = "DiagnosticExpectRefresh_3a_"
    baseline(edge + "denied", refresh + "missing", refresh + "eof", refresh + "last")
    for law, part, old, new in (
            (edge + "written", "move", number("Get", 8), number("Get", 7)),
            (edge + "tested", "load", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
            (edge + "first", "old", number("Get", 5), number("Get", 8)),
            (edge + "second", "return", number("Get", 7), number("Get", 8)),
            (refresh + "saved", "snap", ".Wasm_3a_False32", ".Wasm_3a_True32"),
            (refresh + "saved", "snap", number("Small32", 16), number("Small32", 8)),
            (refresh + "tested", "eof", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
            (refresh + "current", "current", ".Wasm_3a_Ge64", ".Wasm_3a_Gt64"),
            (refresh + "current", "current", number("Small32", 30), number("Small32", 31)),
            (refresh + "exits", "exit", ".Wasm_3a_Ne64", ".Wasm_3a_Eq64"),
            (refresh + "exits", "exit", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"),
            (refresh + "quoted", "tail", number("Const64", 1), number("Const64", 2)),
            (refresh + "zero", "publish", number("Small32", 32), number("Small32", 37)),
            (refresh + "stored", "publish", number("Get", 10), number("Get", 8))):
        piece = "Target_3a_expect__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(law, piece, proof[piece].replace(old, new), law)
    # Keep the actual code. The second signed comparison reads the
    # original index even though the first tested its successor.
    piece = "DiagnosticRefresh_3a_expired"
    assert proof[piece].count("DiagnosticParser_3a_position") == 1
    wrong = proof[piece].replace("DiagnosticParser_3a_position", "DiagnosticAccept_3a_index")
    reject(refresh + "tested", piece, wrong, "successor used as the current token")

    retry = "DiagnosticExpectRetry_3a_"
    short = "DiagnosticExpectShort_3a_"
    baseline(retry + "accepted", short + "trapped")
    for law, part, old, new in (("split", "alias", number("Get", 12), number("Get", 13)),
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
                                ("saved", "store", number("Get", 10), number("Get", 8)),
                                ("saved", "store", number("Get", 14), number("Get", 13))):
        piece = "Target_3a_expect__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(retry + law, piece, proof[piece].replace(old, new), law)
    # A walk needs both saved indices, even if a particular iteration
    # will not inspect them. Move just one snapshot in the input frame.
    for piece, slot in (("DiagnosticExpect_3a_snapshot", 7), ("DiagnosticMatch_3a_locals", 5)):
        old = number("SetAt", slot)
        assert proof[piece].count(old) == 1
        reject(retry + "ready", piece, proof[piece].replace(old, number("SetAt", 6)), "missing snapshot")
    # Leave the program intact and try to justify a trap on a readable row.
    goal = short + "failed"
    outside = "DiagnosticParser_3a_outside"
    inside = "DiagnosticParser_3a_inside"
    dependencies = reached(proof, [goal])
    assert inside in dependencies
    piece, = [k for k in dependencies if k.startswith("DiagnosticReloadTrap_3a_short") and outside in proof[k]]
    reject(goal, piece, proof[piece].replace(outside, inside), "wrong reload bound")

    # A quiet mismatch must execute the real signed guard and both
    # loads in the callee. Check them in the frame that W.enter built.
    stop = "DiagnosticExpectStop_3a_"
    baseline(stop + "linked", stop + "denied")
    for law, part, old, new in (("marked", "mark", number("Small32", 73), number("Small32", 72)),
                                ("tested", "tentative", number("Small32", 72), number("Small32", 73)),
                                ("checked", "fatal", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
                                ("checked", "fatal", number("Small32", 30), number("Small32", 31)),
                                ("checked", "fatal", number("Small32", 31), number("Small32", 30)),
                                ("skipped", "stop", number("Get", 3), number("Get", 6)),
                                ("exit", "return", number("Br", 0), number("Br", 1))):
        piece = "Target_3a_parser__" + part
        assert proof[piece].count(old) == 1, (law, piece)
        reject(stop + law, piece, proof[piece].replace(old, new), law)
    # The invocation must construct the exact three-argument frame.
    piece = stop + "frame"
    old = number("SetAt", 1)
    assert proof[piece].count(old) == 1
    reject(stop + "called", piece, proof[piece].replace(old, number("SetAt", 2)), "misbound cursor")
