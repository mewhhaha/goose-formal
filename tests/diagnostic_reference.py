"""Verify the indexed reference diagnostic through an actual cached size-class query."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
from diagnostic_shapes import Operands
import proof_machine as pm
from trusted import capture, kernel, wasm

MESSAGE = ("cannot reference a resizable value nested in a variable-size prefix or an ADT payload; "
           "reference the owning variable instead")


def source(printer, root, diagnose, address, reference, size, prop):
    """Match the report and the live cache path through all four source helpers."""
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    edits = []
    shape = Operands(printer, "reference", edits)

    def returned(node, fn):
        expect(node["kind"] == 33 and node["symbol"] == fn["symbol"] and node["first"] < 0,
               "expected early reference return")
        edits.append((node, "symbol", -1))

    def test(node, name, target, args):
        shape.op(node, 18, 47, 1)
        callee, actuals = shape.call(n[node["left"]], name, 1)
        expect(callee["id"] == target and len(args) == len(actuals), "wrong reference predicate")
        for value, decl in zip(actuals, args):
            shape.ref(value, decl)
        return callee

    def indexed(expr, p, key, member, expect_type):
        data = n[expr["left"]]
        header = n[data["left"]]
        shape.op(data, 18, 23, types[header["type_id"]]["element"])
        expect(expr["kind"] == 22 and expr["type_id"] == expect_type == types[data["type_id"]]["element"],
               "wrong indexed operand")
        shape.ref(n[expr["right"]], key)
        shape.field(header, p, *member)

    nodes = (4, "nodes", 374, 16)
    properties = (14, "type_properties", 374, 60)

    def column(expr, p, key, ordinal, label, offset):
        base = n[expr["left"]]
        indexed(base, p, key, nodes, 17)
        row = types[base["type_id"]]
        field = chain(row["first"])[ordinal]
        expect(expr["kind"] == 21 and row["size"] == 64 and expr["symbol"] == field["id"]
               and expr["type_id"] == field["type_id"] == 4 and printer.text(field) == label
               and field["integer"] == offset, "wrong node column")
        edits.extend([(field, "integer", offset + 1), (expr, "symbol", -1)])

    def binding(node, routine, ty):
        expect(node["kind"] == 10 and node["type_id"] == ty and symbols[node["symbol"]]["owner"] == routine["id"],
               "changed reference binding")
        return n[node["right"]]

    def borrow(node, routine, p, slot):
        expr = binding(node, routine, node["type_id"])
        shape.op(expr, 18, 49, node["type_id"])
        expect(types[node["type_id"]]["element"] == 17, "reference requires a node")
        indexed(n[expr["left"]], p, slot, nodes, 17)

    def constant(expr, name, value):
        expect(expr["symbol"] >= 0, "missing reference discriminator")
        sym = symbols[expr["symbol"]]
        decl = n[sym["node"]]
        expect(sym["scope"] == 0 and sym["owner"] == -1 and decl["kind"] == 10 and decl["flags"] == 256
               and printer.text(expr) == printer.text(decl) == name, "wrong reference discriminator")
        shape.ref(expr, decl)
        shape.op(n[decl["right"]], 12, value, 5)

    def bound(branch, fn, variable, limit, kind, ty):
        condition, action = shape.branch(branch)
        left, right = shape.pair(condition, 39)
        shape.ref(left, variable)
        shape.op(right, 12, limit, 5)
        shape.op(shape.returns(action, fn), kind, 0, ty)

    fn = n[root]
    expect(fn["kind"] == 3 and symbols[fn["symbol"]]["node"] == root
           and printer.text(fn) == "check_require_referenceable" and fn["left"] == -1, "wrong reference routine")
    p, c, slot = shape.params(fn, ["&Program", "&Checker", "i64"])
    first, render, last = shape.statements(n[fn["right"]])
    condition, action = shape.branch(first)
    addr = test(condition, "check_addressable", address, (p, slot))
    returned(action, fn)
    condition, action = shape.branch(render)
    shape.field(condition, c, 4, "render_reference", 636, 16)
    returned(action, fn)
    condition, action = shape.branch(shape.returns(last, fn))
    eligible = test(condition, "check_referenceable", reference, (p, slot))
    reporter, (owner, token, msg) = shape.call(action, "diagnose", 0, widen=1)
    shape.ref(owner, p)
    column(token, p, slot, 3, "token", 20)
    expect(reporter["id"] == diagnose and msg["kind"] == 14 and printer.text(msg) == f'"{MESSAGE}"',
           "wrong reference report")
    edits.append((msg, "kind", 12))

    p, slot = shape.params(addr, ["&Program", "i64"])
    low, node, reply = shape.statements(n[addr["right"]])
    bound(low, addr, slot, 0, 15, 1)
    borrow(node, addr, p, slot)
    left, _ = shape.pair(shape.returns(reply, addr), 53)
    left, _ = shape.pair(left, 53)
    name, index = shape.pair(left, 53)
    for expr, label, tag in ((name, "N_NAME", 17), (index, "N_INDEX", 22)):
        kind, value = shape.pair(expr, 37)
        shape.field(kind, node, 2, "kind", 64, 16)
        constant(value, label, tag)

    p, slot = shape.params(eligible, ["&Program", "i64"])
    node, guard, member, loop = shape.statements(n[eligible["right"]])
    borrow(node, eligible, p, slot)
    condition, reply = shape.branch(guard)
    shape.op(shape.returns(reply, eligible), 15, 1, 1)
    left, name = shape.pair(condition, 53)
    neg, compare = shape.pair(left, 53)
    ty, zero = shape.pair(neg, 39)
    shape.field(ty, node, 10, "type_id", 64, 48)
    shape.op(zero, 12, 0, 4)
    check, two = shape.pair(compare, 38)
    shape.op(two, 12, 2, 5)
    size_fn, (owner, value, zero) = shape.call(check, "check_size_class", 5, widen=1)
    expect(size_fn["id"] == size, "wrong size-class helper")
    shape.ref(owner, p)
    shape.field(value, node, 10, "type_id", 64, 48)
    shape.op(zero, 12, 0, 5)
    kind, value = shape.pair(name, 37)
    shape.field(kind, node, 2, "kind", 64, 16)
    constant(value, "N_NAME", 17)
    shape.ref(binding(member, eligible, 5), slot)
    expect(loop["kind"] == 30, "no reference owner loop")
    edits.append((loop, "kind", 11))
    condition, reply = shape.branch(shape.statements(n[loop["right"]])[0])
    kind, value = shape.pair(condition, 38)
    column(kind, p, member, 2, "kind", 16)
    constant(value, "N_MEMBER", 21)
    shape.op(shape.returns(reply, eligible), 15, 0, 1)

    p, ty, _ = shape.params(size_fn, ["&Program", "i64", "i64"])
    guard, reply = shape.statements(n[size_fn["right"]])
    bound(guard, size_fn, ty, 13, 12, 5)
    prop_fn, (owner, value, query) = shape.call(shape.returns(reply, size_fn), "check_type_property", 5)
    expect(prop_fn["id"] == prop, "wrong property helper")
    shape.ref(owner, p)
    shape.ref(value, ty)
    shape.op(query, 12, 2, 5)

    p, ty, what = shape.params(prop_fn, ["&Program", "i64", "i64"])
    guard, key, probe = shape.statements(n[prop_fn["right"]])[:3]
    bound(guard, prop_fn, ty, 12, 12, 5)
    product, extra = shape.pair(binding(key, prop_fn, 5), 21, 5)
    shape.ref(extra, what)
    value, factor = shape.pair(product, 23, 5)
    shape.ref(value, ty)
    shape.op(factor, 12, 8, 5)
    guard, reply = shape.branch(probe)
    limit, present = shape.pair(guard, 52)
    lookup, count = shape.pair(limit, 39)
    shape.ref(lookup, key)
    label = n[count["left"]]
    expect(count["kind"] == 20 and count["type_id"] == 5 and label["kind"] == 17
           and label["symbol"] == count["symbol"] and symbols[count["symbol"]]["scope"] == -2
           and printer.text(label) == "len", "wrong cache length")
    edits.append((label, "symbol", -1))
    data, = chain(count["first"])
    shape.op(data, 18, 23, types[n[data["left"]]["type_id"]]["element"])
    shape.field(n[data["left"]], p, *properties)
    value, zero = shape.pair(present, 38)
    indexed(value, p, key, properties, 2)
    shape.op(zero, 12, 0, 2)
    cast, one = shape.pair(shape.returns(reply, prop_fn), 22, 5)
    expect(cast["kind"] == 45 and cast["type_id"] == 5, "wrong property widening")
    edits.append((cast, "kind", 18))
    indexed(n[cast["left"]], p, key, properties, 2)
    shape.op(one, 12, 1, 5)
    return list({(row["id"], key): (row, key, wrong) for row, key, wrong in edits}.values())


def origin(ir, printer, root, diagnose, address, reference, size, prop):
    projection = capture.Projection(ir)
    p, c, _ = printer.chain(printer.nodes[root]["first"])
    for ty, total, columns in (
            (printer.types[p["type_id"]]["element"], 374, [(4, 16, 4), (14, 60, 4)]),
            (printer.types[c["type_id"]]["element"], 2568, [(4, 50, 1)]),
            (17, 64, [(2, 16, 4), (3, 20, 4), (10, 48, 4)])):
        _, _, sizes, offsets, width, _ = projection.record_layout(printer.types[ty], capture=False)
        assert total == width and all((offsets[i], sizes[i]) == (at, size) for i, at, size in columns)
    args = (printer, root, diagnose, address, reference, size, prop)
    for row, key, wrong in source(*args):
        with altered(row, key, wrong):
            try:
                source(*args)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited reference at {row['id']}.{key}")


def quoted(module, i, diagnose, bodies, linked):
    active = {RESOLVER: bodies[RESOLVER], diagnose: bodies[diagnose]}
    quoted = []
    entries = {}
    chunks = {}
    for j, args, result, locals_ in (
            (495, [127, 126, 126], [126], [[4, "i64"], [9, "i32"]]),
            (547, [127, 126], [127], [[3, "i32"], [1, "i64"]]),
            (549, [127, 126], [127], [[8, "i32"], [7, "i64"]]),
            (i, [127, 127, 126], [], [[1, "i32"], [1, "i64"]])):
        reader, abi, entry = module.body(j)
        assert abi == (bytes(args), bytes(result)) and entry["local_groups"] == locals_
        images = wasm.Static(set(), set(), views=set(), longest=len(MESSAGE))
        body = linked(reader, active, images=images)
        assert images.views == ({(45446, len(MESSAGE))} if i == j else set())
        chunks[j] = pm.sequence(pm.parse(body.code))
        active[j] = len(args), body
        entries[j] = entry
        quoted.append(body.declaration(j))

    def block(node):
        assert node[0] == "W.Block"
        return pm.sequence(node[1][0])

    image = module.image(45446, len(MESSAGE))
    assert bytes(image["bytes"]) == MESSAGE.encode()
    property_ = chunks[495]
    assert len(property_) == 26
    cache = block(property_[22])
    probe = block(cache[7])
    assert len(cache) == 62 and len(probe) == 59 and probe[20][0] == "W.If32"
    addr = chunks[547]
    assert len(addr) == 6 and len(block(addr[2])) == 49
    ask = block(addr[2])
    ref = chunks[549]
    assert len(ref) == 2 and len(block(ref[0])) == 36
    read = block(ref[0])
    guards = block(read[31])
    typed = block(guards[0])
    size = block(typed[29])
    loop, = block(read[34])
    assert loop[0] == "W.Loop" and len(typed) == 48
    scan = pm.sequence(loop[1][0])
    first = block(scan[0])
    top, = chunks[i]
    skip, render, last, done = block(top)
    gate = block(skip)
    report = block(last)
    assert len(report) == 47 and report[-1][0] == "W.Call" and len(gate) == 5
    parts = dict(frame=property_[:22], property=block(cache[0]), key=cache[1:7],
                 limit=probe[:20], hit=pm.sequence(probe[20][1][0]), skip=probe[21:23],
                 load=probe[23:54], minus=probe[54:], miss=cache[8:], restore=property_[23:],
                 save=addr[:2], sign=block(ask[0]), address=ask[1:31], kind=ask[31:],
                 exit=addr[3:], select=read[:31], type=typed[:13], widen=typed[13:29],
                 small=block(size[0]), query=size[1:4], store=size[5:], tested=typed[30:],
                 yes=guards[1:], member=read[32:34], row=first[:30], test=first[30:],
                 owner=scan[1:], dead=read[35:], result=ref[1:], before=gate[:2],
                 leave=gate[3:], render=block(render), after=report[:2], quiet=report[3:4],
                 args=report[4:46], done=[done])
    extra = f"""
def reference_code() -> W.Code:
  callee{i}()

def reference_text() -> List<&2,Nat>:
  {wasm.byte_list(image["bytes"])}
"""
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef reference_{part}() -> W.Code:\n  {term}\n"
    return "\n\n".join(quoted) + extra, dict(entries.pop(i), image=image, helpers=entries)


def audit(proof, book, raw, entry):
    caller = entry["reference"]
    i = caller["function_index"]
    functions = {}
    kernel.audit_encoding(book, raw, caller, i, functions)
    for j, child in caller["helpers"].items():
        kernel.audit_encoding(book, raw, child, j, functions)
    resolver = ("callee", RESOLVER)
    assert functions[i][1] == {resolver, ("callee", entry["function_index"]), ("callee", 547), ("callee", 549)}
    assert functions[547][1] == functions[495][1] == {resolver}
    assert functions[549][1] == {resolver, ("callee", 495)}
    prefix = "DiagnosticReference_3a_"
    addr = "DiagnosticReferenceAddress_3a_"
    check = "DiagnosticReferenceType_3a_"
    cache = "DiagnosticReferenceCache_3a_"
    link = "DiagnosticReferenceLink_3a_"
    target = "Target_3a_reference__"
    name = target + "text"
    assert proof[name] == f"{name} : (List -.Q2 -Nat) =\n  " + kernel.vector(map(kernel.nat, caller["image"]["bytes"]))
    assert {f"Target_3a_callee{i}", "Target_3a_callee547", "Target_3a_callee549", "Target_3a_diagnose",
            "CallerTarget_3a_code", prefix + "tested", prefix + "send", target + "done"} <= reached(proof, [prefix + "split"])
    for goal, via in (("negative", "negative"), ("trapped", "absent"), ("bypass", "answered")):
        used = reached(proof, [prefix + goal])
        assert {prefix + "split", prefix + "called", addr + via, addr + "split", addr + "sign", "Wasm_3a_exec"} <= used
    for law in ("recorded", "quiet", "formatted", "repeated", "interleaved"):
        used = reached(proof, [link + law])
        assert {link + "connected", prefix + "chosen", "DiagnosticCall_3a_passed",
                "Wasm_3a_exec", "Record_3a_recorded", target + "text", target + "args"} <= used
        assert {prefix + name for name in ("sends", "entered", "pushed", "called", "advanced", "rendered",
                                          "queried", "supplied", "cut", "passed", "inputs", "stack")} <= used
        assert {addr + name for name in ("sign", "read", "tested", "answered", "split", "position")} <= used
        assert {check + name for name in ("fetched", "signed", "widened__type", "eligible", "supplied", "resumed",
                                         "tested", "early", "inspected", "stopping", "stopped", "answered", "split")} <= used
        assert {cache + name for name in ("frame", "property", "computed", "limit", "seen", "loaded", "minus",
                                         "cached", "value__read", "queried", "completed", "split")} <= used
        assert {f"Target_3a_callee{j}" for j in caller["helpers"]} <= used

    # Exercise active operands, both cache reads, and at least one inert
    # instruction in each helper. The encoded statement covers all bytes.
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
                raise AssertionError(f"accepted edited reference or helper at {at}")

    edits(caller, ((5, 0, 1), (7, 2, 1), (9, 0xa3, 0xa5), (12, 0, 1), (14, 1, 0),
                   (19, 1, 0), (27, 50, 49), (39, 0x2d, 0x2c), (42, 0x45, 0x1a), (46, 1, 0),
                   (53, 2, 1), (55, 0xa5, 0xa3), (58, 0, 1), (60, 0, 1), (70, 16, 12),
                   (116, 2, 1), (122, 0x5a, 0x56), (140, 6, 5), (150, 20, 16), (165, 0xac, 0xad),
                   (167, 0x86, 0x87), (172, 0x0f, 0x0e), (174, 0x86, 0x85)))
    edits(caller["helpers"][547], ((1, 1, 0), (9, 1, 0), (12, 0x59, 0x55), (20, 1, 0), (31, 16, 12),
                                  (83, 0x5a, 0x56), (101, 6, 5), (113, 16, 20), (130, 17, 22), (163, 22, 21),
                                  (164, 0x51, 0x52), (197, 21, 22), (270, 3, 2), (274, 2, 3)))
    edits(caller["helpers"][549], ((11, 16, 12), (63, 0x5a, 0x56), (81, 6, 5), (99, 48, 52),
                                  (116, 0x48, 0x49), (132, 48, 52), (147, 0xac, 0xad), (160, 13, 12),
                                  (176, 2, 1), (178, 0xef, 0xee), (188, 2, 3), (218, 17, 22),
                                  (221, 1, 0), (231, 1, 0), (249, 16, 12), (301, 0x5a, 0x56),
                                  (329, 16, 20), (346, 21, 22), (356, 3, 2), (2183, 0, 1)))
    edits(caller["helpers"][495], ((5, 8, 16), (74, 0x24, 0x23), (87, 12, 13), (101, 8, 4), (102, 0x7e, 0x7c),
                                  (104, 2, 1), (105, 0x7c, 0x7d), (121, 60, 64), (167, 0x53, 0x54),
                                  (179, 60, 64), (231, 0x5a, 0x56), (254, 0x2c, 0x2d), (259, 0x47, 0x46),
                                  (266, 0, 1), (276, 60, 64), (328, 0x5a, 0x56), (351, 0x2c, 0x2d),
                                  (354, 0xac, 0xad), (356, 1, 2), (357, 0x7d, 0x7c), (361, 1, 0),
                                  (372, 20, 16), (3335, 7, 8), (3339, 3, 4)))


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    target = "Target_3a_reference__"
    checks = [
        ("Address", "sign", "sign", "GeS64", "GtS64"),
        ("Address", "read", "address", "Ge64", "Gt64"),
        ("Type", "fetched", "select", "Ge64", "Gt64"),
        ("Type", "signed", "type", "LtS32", "LeS32"),
        ("Type", "widened__type", "widen", "ExtendS32", "Extend32"),
        ("Type", "eligible", "small", "GeS64", "GtS64"),
        ("Cache", "property", "property", "GeS64", "GtS64"),
        ("Cache", "computed", "key", "Mul64", "Add64"),
        ("Cache", "limit", "limit", "LtS64", "LeS64"),
        ("Cache", "seen", "hit", "Ne32", "Eq32"),
        ("Cache", "loaded", "load", "LoadS8", "Load8"),
        ("Cache", "minus", "minus", "Sub64", "Add64"),
        ("", "supplied", "args", "ExtendS32", "Extend32"),
    ]
    edits = [(module, goal, piece, ".Wasm_3a_" + op, ".Wasm_3a_" + new)
             for module, goal, piece, op, new in checks]
    for module, goal, piece, op, old, new in (
            ("Address", "sign", "sign", "Br", 1, 0),
            ("Address", "tested", "kind", "Const64", 22, 21),
            ("Address", "split", "exit", "Get", 2, 3),
            ("Type", "signed", "type", "Small32", 48, 52),
            ("Type", "eligible", "small", "Const64", 13, 12),
            ("Type", "supplied", "query", "Const64", 2, 3),
            ("Type", "tested", "tested", "Const64", 17, 22),
            ("Type", "inspected", "test", "Const64", 21, 22),
            ("Type", "inspected", "test", "Br", 3, 2),
            ("Cache", "frame", "frame", "Tee", 7, 6),
            ("Cache", "computed", "key", "Const64", 8, 7),
            ("Cache", "limit", "limit", "Small32", 60, 56),
            ("Cache", "seen", "hit", "Small32", 60, 56),
            ("Cache", "loaded", "load", "Small32", 60, 56),
            ("Cache", "minus", "minus", "Const64", 1, 2),
            ("", "pushed", "before", "Get", 2, 1),
            ("", "rendered", "render", "Small32", 50, 49),
            ("", "entered", "after", "Get", 2, 1),
            ("", "supplied", "args", "Small32", 20, 16),
            ("", "supplied", "args", "StaticView", 6, 7)):
        edits.append((module, goal, piece, number(op, old), number(op, new)))
    points = [("DiagnosticReference" + module + "_3a_" + goal, target + piece, old, new)
              for module, goal, piece, old, new in edits]
    baseline(*sorted({goal for goal, *_ in points}))
    for goal, piece, old, new in points:
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
