"""Pin type_reindex's signed guard, the immediate return and the caller resumption."""
from changes import reached
from diagnostic_call import RESOLVER, altered, expect
import proof_machine as pm
from trusted import kernel


def source(printer, root):
    n, types, symbols, chain = printer.nodes, printer.types, printer.symbols, printer.chain
    fn = n[root]
    expect(fn["kind"] == 3 and printer.text(fn) == "type_reindex" and fn["left"] == -1
           and symbols[fn["symbol"]]["node"] == root, "wrong reindex routine")
    p, index = chain(fn["first"])
    expect(p["kind"] == index["kind"] == 4 and printer.type(p["type_id"]) == "&Program"
           and index["type_id"] == 5 and printer.text(p) == "p" and printer.text(index) == "id",
           "changed reindex parameters")

    def binding(ref, decl):
        symbol = symbols[decl["symbol"]]
        expect(ref["kind"] == 17 and ref["symbol"] == decl["symbol"] and symbol["node"] == decl["id"]
               and symbol["owner"] == root and ref["type_id"] == decl["type_id"] == symbol["type_id"],
               "wrong reindex argument")

    body = n[fn["right"]]
    branch = n[body["first"]]
    expect(body["kind"] == 11 and branch["kind"] == 27 and branch["third"] == -1 and branch["next"] >= 0,
           "expected first reindex guard")
    test = n[branch["left"]]
    sign, limit = n[test["left"]], n[test["right"]]
    expect(test["kind"] == sign["kind"] == limit["kind"] == 19
           and test["type_id"] == sign["type_id"] == limit["type_id"] == 1
           and (test["integer"], sign["integer"], limit["integer"]) == (53, 39, 42), "wrong reindex guard")
    lower, zero = n[sign["left"]], n[sign["right"]]
    upper, field = n[limit["left"]], n[limit["right"]]
    binding(lower, index)
    binding(upper, index)
    expect(zero["kind"] == 12 and zero["integer"] == 0 and zero["type_id"] == 5, "wrong reindex lower bound")
    base = n[field["left"]]
    owner = n[base["left"]]
    ptr = types[p["type_id"]]
    binding(owner, p)
    expect(base["kind"] == 18 and base["integer"] == 23 and ptr["kind"] == 7
           and ptr["size"] == 4 and ptr["element"] == base["type_id"], "wrong reindex reference")
    layout = types[base["type_id"]]
    decl = chain(layout["first"])[18]
    expect(layout["kind"] == 8 and layout["size"] == 374 and decl["kind"] == 6 and printer.text(decl) == "type_indexed"
           and decl["integer"] == 76 and field["kind"] == 21 and field["symbol"] == decl["id"]
           and field["type_id"] == decl["type_id"] == 5, "wrong reindex limit")
    arm = n[branch["right"]]
    stop = n[arm["first"]]
    expect(arm["kind"] == 11 and stop["kind"] == 33 and stop["symbol"] == fn["symbol"]
           and stop["left"] == stop["first"] == stop["next"] == -1, "wrong reindex early return")
    return [(test, "integer", 52), (sign, "integer", 40), (limit, "integer", 41), (zero, "integer", 1),
            (lower, "symbol", p["symbol"]), (upper, "symbol", p["symbol"]), (owner, "symbol", index["symbol"]),
            (base, "integer", 24), (decl, "integer", 68), (field, "symbol", decl["next"]),
            (branch, "third", branch["right"]), (stop, "symbol", p["symbol"]), (stop, "left", zero["id"])]


def origin(printer, root):
    for row, key, wrong in source(printer, root):
        with altered(row, key, wrong):
            try:
                source(printer, root)
            except ValueError:
                continue
            raise AssertionError(f"accepted edited type_reindex at {row['id']}.{key}")


def quoted(module, bodies, linked):
    reader, abi, entry = module.body(184)
    assert abi == (bytes([127, 126]), b"") and entry["local_groups"] == [[5, "i64"], [2, "i32"]]
    body = linked(reader, {RESOLVER: bodies[RESOLVER]})
    outer, = pm.sequence(pm.parse(body.code))
    assert outer[0] == "W.Block"
    top = pm.sequence(outer[1][0])
    assert top[0][0] == "W.Block"
    inner, jump = pm.sequence(top[0][1][0])
    assert inner[0] == "W.Block" and jump[0] == "W.Step"
    guard = pm.sequence(inner[1][0])
    assert len(guard) == 17 and guard[3][1][0][0] == guard[16][1][0][0] == "W.BrIf"
    parts = dict(sign=guard[:3], limit=guard[4:16], suffix=top[1:])
    extra = body.declaration(184)
    for part, ops in parts.items():
        term = pm.body(ops, "W.End{}").replace("Target.", "")
        extra += f"\ndef index_{part}() -> W.Code:\n  {term}\n"
    return extra, entry, body


def audit(proof, book, raw, entry):
    child = entry["pending"]["indexer"]
    functions = {}
    kernel.audit_encoding(book, raw, child, 184, functions)
    assert functions[184][1] == {("callee", RESOLVER)}
    prefix = "DiagnosticReindex_3a_"
    used = reached(proof, [prefix + "continued"])
    assert {prefix + name for name in ("returned", "split", "jumped", "sign", "bound", "indexed",
                                        "branch", "passed", "outside", "frame", "state", "resumed")} <= used
    assert {"DiagnosticPendingPath_3a_outer", "DiagnosticPendingStore_3a_assigned", "DiagnosticPendingStore_3a_call",
            "DiagnosticExpectStop_3a_resumed", "Wasm_3a_exec", "Wasm_3a_resume", "Signed_3a_reverse",
            "Target_3a_callee184", "Target_3a_index__suffix", "Target_3a_pending__after"} <= used
    start = child["instruction_offset"]
    for at, old, new in ((7, 1, 0), (9, 0, 1), (10, 0x53, 0x54), (12, 0, 1), (14, 1, 0), (16, 0, 1),
                         (18, 0xf6, 0xf5), (21, 0xfd, 0xfc), (24, 0xcc, 0xc4), (28, 8, 4), (33, 8, 4),
                         (37, 0x29, 0x28), (40, 0x53, 0x57), (42, 1, 0), (45, 1, 0), (50, 7, 6)):
        changed = bytearray(raw)
        assert changed[start + at] == old
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, child, 184)
        except ValueError as exc:
            assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
        else:
            raise AssertionError(f"accepted edited type_reindex at {at}")


def reject_steps(proof, baseline, reject):
    def number(op, n):
        return f"(.Wasm_3a_{op}, ({kernel.nat(n)},"

    prefix = "DiagnosticReindex_3a_"
    store = "DiagnosticPendingStore_3a_"
    sign, limit = "Target_3a_index__sign", "Target_3a_index__limit"
    edits = [(prefix + "sign", sign, ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
             (prefix + "sign", sign, number("Get", 1), number("Get", 0)),
             (prefix + "sign", sign, number("Const64", 0), number("Const64", 1)),
             (prefix + "bound", limit, ".Wasm_3a_LtS64", ".Wasm_3a_LeS64"),
             (prefix + "bound", limit, number("Get", 1), number("Get", 0)),
             (prefix + "bound", limit, number("Small32", 76), number("Small32", 68)),
             (prefix + "bound", prefix + "indexed", number("Cell", 76), number("Cell", 68)),
             (prefix + "split", prefix + "next", number("BrIf", 0), number("BrIf", 1)),
             (prefix + "split", prefix + "limit", number("BrIf", 1), number("BrIf", 0)),
             (prefix + "split", prefix + "stop", number("Br", 1), number("Br", 0)),
             (store + "split", store + "call", number("Groups", 56), number("Groups", 55))]
    baseline(*sorted({goal for goal, *_ in edits}))
    for goal, piece, old, new in edits:
        assert proof[piece].count(old) == 1, (goal, piece)
        reject(goal, piece, proof[piece].replace(old, new), piece)
