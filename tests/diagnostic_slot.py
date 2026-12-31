"""Check the first non-owner copy diagnostic on a reachable, non-aggregate slot."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import capture, kernel, wasm

MESSAGE = "non-fixed storage requires explicit copy when passed or stored by value"


def source(printer, root, diagnose, address, size, owner):
    """Match both type probes, the selected owner arm, and the argument loads."""
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    edits = []
    shape = Operands(printer, "slot", edits)

    def signed(expr, param):
        left, right = shape.pair(expr, 39)
        shape.ref(left, param)
        shape.op(right, 12, 0, 5)

    def indexed(expr, p, key, member, expect_type):
        data = n[expr["left"]]
        header = n[data["left"]]
        shape.op(data, 18, 23, types[header["type_id"]]["element"])
        expect(expr["kind"] == 22 and expr["type_id"] == expect_type == types[data["type_id"]]["element"],
               "wrong indexed operand")
        shape.ref(n[expr["right"]], key)
        shape.field(header, p, *member)

    def borrowed(node, routine, p, key):
        expr = n[node["right"]]
        expect(node["kind"] == 10 and symbols[node["symbol"]]["owner"] == routine["id"]
               and types[node["type_id"]]["element"] == 20, "expected slot type binding")
        shape.op(expr, 18, 49, node["type_id"])
        indexed(n[expr["left"]], p, key, (5, "types", 374, 20), 20)

    def kind(expr, binding, op, label, value):
        field, ident = shape.pair(expr, op)
        shape.field(field, binding, 0, "kind", 180, 0)
        expect(ident["symbol"] >= 0, "missing slot discriminator")
        sym = symbols[ident["symbol"]]
        decl = n[sym["node"]]
        expect(sym["scope"] == 0 and sym["owner"] == -1 and decl["kind"] == 10 and decl["flags"] == 256
               and printer.text(ident) == printer.text(decl) == label, "wrong slot discriminator")
        shape.ref(ident, decl)
        shape.op(n[decl["right"]], 12, value, 5)

    fn = n[root]
    expect(fn["kind"] == 3 and symbols[fn["symbol"]]["node"] == root
           and printer.text(fn) == "check_slot_value" and fn["left"] == -1, "wrong slot routine")
    p, c, value, target, aggregate = shape.params(fn, ["&Program", "&Checker", "i64", "i64", "bool"])

    def column(expr, ordinal, label, offset):
        base = n[expr["left"]]
        indexed(base, p, value, (4, "nodes", 374, 16), 17)
        row = types[base["type_id"]]
        field = chain(row["first"])[ordinal]
        expect(expr["kind"] == 21 and row["size"] == 64 and expr["symbol"] == field["id"]
               and expr["type_id"] == field["type_id"] == 4 and printer.text(field) == label
               and field["integer"] == offset, "wrong slot node column")
        edits.extend([(field, "integer", offset + 1), (expr, "symbol", -1)])

    low, table, skip, guard, _ = shape.statements(n[fn["right"]])
    condition, action = shape.branch(low)
    left, right = shape.pair(condition, 53)
    signed(left, value)
    signed(right, target)
    expect(action["kind"] == 33 and action["symbol"] == fn["symbol"] and action["first"] < 0,
           "expected early slot return")
    edits.append((action, "symbol", -1))
    borrowed(table, fn, p, target)
    expect(skip["kind"] == 27 and skip["third"] == -1, "wrong aggregate branch")
    edits.append((skip, "third", skip["right"]))
    aggregate_test, _ = shape.pair(n[skip["left"]], 52)
    shape.ref(aggregate_test, aggregate)

    tests, branch = shape.branch(guard)
    tests, last = shape.pair(tests, 52)
    tests, actual = shape.pair(tests, 52)
    tests, addr = shape.pair(tests, 52)
    tests, type_test = shape.pair(tests, 52)
    reach, expected = shape.pair(tests, 52)
    shape.field(reach, c, 73, "reachable", 636, 292)
    for check, widen in ((expected, None), (actual, 1)):
        query, zero = shape.pair(check, 40)
        shape.op(zero, 12, 0, 5)
        helper, (program, ty, depth) = shape.call(query, "check_size_class", 5, widen=widen)
        expect(helper["id"] == size, "wrong slot size query")
        shape.ref(program, p)
        shape.op(depth, 12, 0, 5)
        if widen is None:
            shape.ref(ty, target)
        else:
            column(ty, 10, "type_id", 48)
    kind(type_test, table, 38, "TY_REF", 7)
    callee, (record, arg) = shape.call(addr, "check_addressable", 1)
    expect(callee["id"] == address, "wrong slot address predicate")
    shape.ref(record, p)
    shape.ref(arg, value)
    shape.op(last, 18, 47, 1)
    returning, _ = shape.pair(n[last["left"]], 52)
    shape.field(returning, c, 75, "returning", 636, 300)

    expect(branch["kind"] == 27 and branch["third"] >= 0, "expected both owner arms")
    edits.append((branch, "third", branch["right"]))
    # root_struct_type takes a const Program&. The caller has Program&.
    test = n[branch["left"]]
    label = n[test["left"]]
    called = n[owner]
    program, ty = chain(test["first"])
    ptr, expected_type = shape.params(called, ["&Program", "i64"])
    given, formal = types[program["type_id"]], types[ptr["type_id"]]
    expect(given["kind"] == formal["kind"] == 7 and given["element"] == formal["element"] == 35
           and given["flags"] == 0 and formal["flags"] == 4 and ty["type_id"] == expected_type["type_id"] == 5,
           "wrong const owner query")
    expect(test["kind"] == 20 and test["type_id"] == 1 and label["kind"] == 17 and called["kind"] == 3
           and label["symbol"] == test["symbol"] == called["symbol"] and symbols[called["symbol"]]["node"] == owner
           and printer.text(label) == printer.text(called) == "root_struct_type", "wrong owner predicate")
    edits.extend([(label, "symbol", -1), (ptr, "type_id", program["type_id"])])
    shape.ref(program, p)
    shape.ref(ty, target)
    report, = shape.statements(n[branch["third"]])
    reporter, (program, token, msg) = shape.call(report, "diagnose", 0, widen=1)
    shape.ref(program, p)
    column(token, 3, "token", 20)
    expect(reporter["id"] == diagnose and msg["kind"] == 14 and printer.text(msg) == f'"{MESSAGE}"',
           "wrong slot report")
    edits.append((msg, "kind", 12))

    program, ty = shape.params(called, ["&Program", "i64"])
    low, row, last = shape.statements(n[called["right"]])
    condition, action = shape.branch(low)
    signed(condition, ty)
    shape.op(shape.returns(action, called), 15, 0, 1)
    borrowed(row, called, program, ty)
    first = shape.returns(last, called)
    for _ in range(3):
        first, _ = shape.pair(first, 52)
    kind(first, row, 37, "TY_STRUCT", 8)
    return list({(row["id"], key): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(ir, printer, root, diagnose, address, size, owner):
    projection = capture.Projection(ir)
    for ty, total, columns in (
            (35, 374, [(4, 16, 4), (5, 20, 4), (14, 60, 4)]), (200, 2568, [(73, 1448, 1), (75, 1450, 1)]),
            (17, 64, [(2, 16, 4), (3, 20, 4), (10, 48, 4)]), (20, 180, [(0, 0, 8)])):
        _, _, sizes, offsets, width, _ = projection.record_layout(printer.types[ty], capture=False)
        assert total == width and all((offsets[i], sizes[i]) == (at, size) for i, at, size in columns)
    args = (printer, root, diagnose, address, size, owner)
    for row, key, wrong in source(*args):
        with altered(row, key, wrong):
            try:
                source(*args)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited slot at {row['id']}.{key}")


def quoted(module, i, diagnose, bodies, linked):
    active = {RESOLVER: bodies[RESOLVER], diagnose: bodies[diagnose]}
    # The property and address helper declarations are shared with the
    # reference diagnostic. Keep their resolutions identical here.
    for j, arity in ((495, 3), (547, 2)):
        active[j] = arity, linked(module.body(j)[0], active)
    reader, abi, child = module.body(145)
    assert abi == (bytes([127, 126]), bytes([127])) and child["local_groups"] == [[4, "i32"], [2, "i64"]]
    owner = linked(reader, active)
    active[145] = 2, owner
    reader, abi, entry = module.body(i)
    assert abi == (bytes([127, 127, 126, 126, 127]), b"") and entry["local_groups"] == [[3, "i32"], [5, "i64"]]
    images = wasm.Static(set(), set(), views=set(), longest=131)
    caller = linked(reader, active, images=images)
    assert images.views == {(45570, 74), (45644, 54), (45698, 71), (45769, 131)}
    image = module.image(45698, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()

    def block(node):
        assert node[0] == "W.Block"
        return pm.sequence(node[1][0])

    def yes(node):
        assert node[0] == "W.If32"
        return pm.sequence(node[1][0])

    head = pm.sequence(pm.parse(owner.code))
    assert len(head) == 6
    nested = block(head[2])
    assert len(nested) == 47 and nested[42][0] == "W.If32"
    top, = pm.sequence(pm.parse(caller.code))
    start = block(top)
    tests = block(start[37])
    assert len(start) == 40 and len(tests) == 18
    expect_size = yes(tests[10])
    probe = block(expect_size[6])
    actual_size = yes(tests[13])
    lookup = block(actual_size[47])
    choice = block(tests[17])
    before = block(choice[0])
    assert len(probe) == 7 and len(lookup) == 9
    assert len(choice) == 44 and choice[-1][0] == "W.Call" and before[2][0] == "W.Call"
    parts = dict(start=start[:4], sign=block(start[4]), read=start[5:36], aggregate=block(start[36]),
                 later=start[38:], reachable=tests[:10], expected=expect_size[:6],
                 low=block(probe[0]), query=probe[1:4], save=probe[5:], positive=expect_size[7:],
                 kind=tests[11:12], address=yes(tests[12]), actual=actual_size[:47],
                 narrow=block(lookup[0]), key=lookup[1:4], restore=lookup[5:], classified=actual_size[48:],
                 returning=tests[14:17], owner=before[:2], alternative=before[3:], args=choice[1:43],
                 frame=head[:2], exit=head[3:], bound=block(nested[0]), fetch=nested[1:32], check=nested[32:])
    extra = f"""
def slot_code() -> W.Code:
  callee{i}()

def slot_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef slot_{part}() -> W.Code:\n  {term}\n"
    return owner.declaration(145) + "\n\n" + caller.declaration(i) + extra, dict(entry, image=image, owner=child)


def audit(proof, book, raw, entry):
    caller = entry["slot"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    kernel.audit_encoding(book, raw, caller["owner"], 145, functions)
    resolver = ("callee", RESOLVER)
    assert functions[i][1] == {resolver, ("callee", entry["function_index"]), ("callee", 547),
                               ("callee", 495), ("callee", 145)}
    assert functions[145][1] == {resolver}
    shared = entry["reference"]["helpers"]
    assert {495, 547} <= shared.keys()
    prefix = "DiagnosticSlot_3a_"
    size = "DiagnosticSlotSize_3a_"
    owner = "DiagnosticSlotOwner_3a_"
    start = "DiagnosticSlotEntry_3a_"
    link = "DiagnosticSlotLink_3a_"
    target = "Target_3a_slot__"
    name = target + "text"
    assert proof[name] == f"{name} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    bound = {f"Target_3a_callee{i}", "Target_3a_callee547", "Target_3a_callee495",
             "Target_3a_callee145", "Target_3a_diagnose", "CallerTarget_3a_code",
             prefix + "owner", prefix + "invoke", start + "fetch", target + "later", target + "alternative"}
    assert bound <= reached(proof, [prefix + "split"])
    for goal, via in (("negative", "skipped"), ("missing", "decision"), ("trapped", "absent")):
        used = reached(proof, [prefix + goal])
        assert {prefix + "split", start + via, start + "sign", "Wasm_3a_exec"} <= used
    used = reached(proof, [prefix + "missing__node"])
    assert {prefix + "split", prefix + "bad__address", prefix + "expected", start + "passed",
            size + "tested", "DiagnosticReferenceAddress_3a_absent", "DiagnosticReferenceCache_3a_completed",
            "Target_3a_callee495", "Target_3a_callee547", "Wasm_3a_exec"} <= used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [link + law])
        assert {link + "connected", prefix + "chosen", "DiagnosticCall_3a_passed",
                "Wasm_3a_exec", "Record_3a_recorded", target + "text", target + "args"} <= used
        assert {prefix + name for name in ("sends", "expected", "tested", "stack", "handoff",
                                          "resumed", "alternative", "called", "supplied", "cut", "passed")} <= used
        assert {start + name for name in ("passed", "enter", "sign", "skip", "read")} <= used
        assert {size + name for name in ("tested", "eligible", "nonref", "addressed", "selected",
                                        "property", "classified", "compared", "type__id")} <= used
        assert {owner + name for name in ("answered", "sign", "fetch", "checked", "split", "program")} <= used
        assert {"DiagnosticReferenceAddress_3a_answered", "DiagnosticReferenceCache_3a_completed",
                "Target_3a_callee145", "Target_3a_callee495", "Target_3a_callee547"} <= used

    # Pin both active and skipped arm bytes, including both size-class
    # queries, the alias save/restore, and the unselected owner message.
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
                raise AssertionError(f"accepted edited slot at {at}")

    edits(caller, ((3, 4, 3), (15, 2, 3), (18, 0x53, 0x55), (22, 3, 2), (25, 0x59, 0x55),
                   (27, 1, 0), (41, 20, 16), (87, 3, 2), (93, 0x5a, 0x56), (111, 0xb4, 0xb0),
                   (120, 6, 5), (121, 0x45, 0x1a), (160, 0xef, 0xee), (638, 0xa8, 0xaa),
                   (651, 0x2d, 0x2c), (661, 3, 2), (674, 13, 12), (675, 0x59, 0x55), (690, 2, 1),
                   (692, 0xef, 0xee), (703, 0x55, 0x59), (732, 7, 8), (733, 0x52, 0x51),
                   (743, 2, 3), (745, 0xa3, 0xa5), (766, 16, 20), (818, 0x5a, 0x56),
                   (846, 48, 52), (861, 0xac, 0xad), (868, 11, 10), (878, 13, 12), (898, 2, 3),
                   (900, 0xef, 0xee), (907, 11, 10), (915, 0x55, 0x59), (931, 0xaa, 0xa8),
                   (956, 0xaa, 0xa9), (969, 0, 1), (977, 3, 2), (979, 0x91, 0x92), (983, 0, 1),
                   (1092, 0xcc, 0xcd), (1102, 1, 0), (1115, 16, 20), (1161, 2, 3), (1167, 0x5a, 0x56),
                   (1185, 6, 5), (1195, 20, 16), (1210, 0xac, 0xad), (1212, 0x82, 0x83),
                   (1219, 0x86, 0x87), (1247, 7, 8), (1443, 0xc9, 0xca), (1454, 0, 1)))
    edits(caller["owner"], ((3, 3, 4), (9, 1, 0), (12, 0x59, 0x55), (20, 1, 0), (31, 20, 16),
                            (83, 0x5a, 0x56), (101, 0xb4, 0xb0), (125, 0x29, 0x28), (129, 8, 7),
                            (130, 0x51, 0x52), (142, 24, 16), (450, 0x0c, 0x0d), (454, 3, 2), (458, 2, 3)))


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    target = "Target_3a_slot__"
    checks = [
        ("Owner", "sign", "bound", "GeS64", "GtS64"),
        ("Owner", "fetch", "fetch", "Ge64", "Gt64"),
        ("Entry", "sign", "sign", "LtS64", "LeS64"),
        ("Entry", "sign", "sign", "GeS64", "GtS64"),
        ("Entry", "read", "read", "Ge64", "Gt64"),
        ("Size", "eligible", "low", "GeS64", "GtS64"),
        ("Size", "tested", "positive", "GtS64", "LtS64"),
        ("Size", "type__id", "actual", "ExtendS32", "Extend32"),
        ("Size", "type__id", "actual", "Ge64", "Gt64"),
        ("Size", "compared", "narrow", "GeS64", "GtS64"),
        ("Size", "classified", "classified", "GtS64", "LtS64"),
        ("", "expected", "reachable", "Load8", "LoadS8"),
        ("", "tested", "returning", "Load8", "LoadS8"),
        ("", "supplied", "args", "ExtendS32", "Extend32"),
        ("", "supplied", "args", "Ge64", "Gt64"),
    ]
    edits = [(module, goal, piece, ".Wasm_3a_" + op, ".Wasm_3a_" + new)
             for module, goal, piece, op, new in checks]
    for module, goal, piece, op, old, new in (
            ("Owner", "sign", "bound", "Get", 1, 0),
            ("Owner", "fetch", "fetch", "Small32", 180, 176),
            ("Owner", "checked", "check", "Const64", 8, 5),
            ("Owner", "split", "exit", "Get", 2, 1),
            ("Entry", "opened", "start", "Get", 4, 3),
            ("Entry", "read", "read", "Small32", 20, 16),
            ("Entry", "read", "read", "Small32", 180, 176),
            ("Entry", "skip", "aggregate", "Get", 6, 3),
            ("Size", "eligible", "low", "Const64", 13, 12),
            ("Size", "tested", "query", "Const64", 2, 3),
            ("Size", "tested", "expected", "Get", 3, 2),
            ("Size", "nonref", "kind", "Const64", 7, 5),
            ("Size", "addressed", "address", "Get", 2, 3),
            ("", "bad__address", "address", "Get", 0, 1),
            ("Size", "type__id", "actual", "Small32", 48, 52),
            ("Size", "compared", "narrow", "Const64", 13, 12),
            ("Size", "classified", "key", "Const64", 2, 3),
            ("Size", "classified", "restore", "Get", 6, 5),
            ("", "alternative", "owner", "Get", 3, 2),
            ("", "supplied", "args", "Small32", 20, 16),
            ("", "supplied", "args", "StaticView", 2, 3)):
        edits.append((module, goal, piece, number(op, old), number(op, new)))
    points = [("DiagnosticSlot" + module + "_3a_" + goal, target + piece, old, new)
              for module, goal, piece, old, new in edits]
    baseline(*sorted({goal for goal, *_ in points}))
    for goal, piece, old, new in points:
        if piece == target + "aggregate":
            # The first local read is the guard. Later occurrences are
            # in the unentered arm after local 6 has been overwritten.
            first = "=\n  (.Wasm_3a_Step, ("
            old, new = first + old, first + new
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
