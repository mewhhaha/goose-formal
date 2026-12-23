"""Change every node of a small checked program and expect a mismatch."""
import itertools
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import bodies, frontend, typed

GOOSEW = os.environ["GOOSEW"]
SOURCE = ROOT / "tests/bodies.goose"
TYPED = ROOT / "tests/typed.goose"
WIDTHS = ROOT / "tests/widths.goose"
UNSUPPORTED = ROOT / "tests/unsupported.goose"
LINKS = "left", "right", "third", "first", "next"
# A selection of the flags. The results of the checker's own analyses are not compared.
FLAGS = 0, 1, 2, 5, 9, 10, 11, 14, 23, 24, 29, 30, 34, 39, 41, 47
# The bounds flag is the checker's own claim, not part of the expression.
CLAIMS = {(22, 14)}
# Jumps and returns name the loop or function that they leave.
JUMPS = {33, 34, 35}
# Each pair has the same length, so only the expression itself changes.
EDITS = [("x * by", "x / by"), ("x, x + 1", "x + 1, x"), ("t.used = true;", "t.used= false;"), ("i; i++", "i; i--"),
         ("i < limit && !(", "!(i < limit && "), ("i++; }", "}i++; "), ("k % 3; }", "k % 4; }"), ("0x10", "0x11"),
         ("z: a, x: b", "x: b, z: a"), ("[1, 2, 3]", "[1, 3, 2]"), ("[1..]", "[..1]"), ("1.5e1", "1.5e2"),
         ("total as! u8", "total as  u8"), ("{ p.x }", "{ q.x }"), ("{ p.x }", "{ p.y }"), ('"abc"', '"abd"'),
         ("(pick, 5)", "(pick   )"), ("continue;", "break;   "), ("for x, i in", "for i, x in"),
         ("var best", "let best"), ("c, d = pair", "d, c = pair"), ("let a, b", "let b, a"),
         ("if up { return x * by; }", "if up { x * by; }       "), ("- (small as i64) + d", "+ (small as i64) - d"),
         ("{ break; }", "{        }"), ("&& !(flag || t.used)", "&& (!flag || t.used)")]


def load(source=SOURCE):
    raw = subprocess.run([GOOSEW, "--library", "-O2", "--check", "--dump-ir", source],
                         check=True, capture_output=True).stdout
    ir = json.loads(raw)
    files = [Path(p).read_bytes() for p in ir["sources"]]
    return ir, files


def audited(ir, files):
    audit = frontend.Interfaces(ir, None, {0: files[0]}, dict(enumerate(files[1:], 1)))
    audit.check()
    return audit


def rejected(check, *args):
    try:
        check(*args)
    except (ValueError, KeyError):
        return True
    return False


def spelling(audit, n):
    return audit.tokens[n["token"]]["text"]


def reachable(nodes, stack):
    reach = set()
    while stack:
        i = stack.pop()
        if i != -1:
            reach.add(i)
            stack += (nodes[i][link] for link in LINKS)
    return reach


def node_changes(audit):
    nodes = audit.nodes
    copies = {root: [n["id"] for n in nodes if n["kind"] == 3 and n["origin"] == root] for root in audit.functions}
    changes, kinds = 0, set()
    for root, found in copies.items():
        # The declarations of copies and generated helpers are compared as well.
        written = reachable(nodes, [nodes[root]["right"], *(nodes[i][link] for i in found for link in LINKS[:4])])
        called = {nodes[i]["symbol"] for i in written if nodes[i]["kind"] == 20}
        generated = reachable(nodes, [n[link] for n in nodes if n["kind"] == 3 and n["symbol"] in called
                                      and spelling(audit, n).startswith("__goose_operation") for link in LINKS[:4]])
        for i in sorted(written | generated):
            n = nodes[i]
            kinds.add(n["kind"])
            values = {"kind": [12, 17, 19], "token": [n["token"] - 1, n["token"] + 1], "integer": [n["integer"] + 1],
                      "flags": [n["flags"] ^ 1 << b for b in FLAGS]}
            if n["kind"] in JUMPS:
                values["symbol"] = [-1, *(m["symbol" if n["kind"] == 33 else "id"] for m in nodes
                                          if m["kind"] in ((3,) if n["kind"] == 33 else (28, 29, 30)))]
            if i in generated:
                # No source position corresponds to these.
                del values["token"]
            for link in LINKS:
                # Drop the child, skip over it, or point at another node.
                child = n[link]
                values[link] = [-1, root] if child == -1 else [-1, root, *(nodes[child][k] for k in LINKS)]
            for key, choices in values.items():
                old = n[key]
                for value in {*choices} - {old}:
                    n[key] = value
                    # Falling off the end of a procedure is the same as returning there.
                    end = key == "first" and nodes[old]["flags"] & bodies.IMPLICIT and value == nodes[old]["first"]
                    if not rejected(bodies.compare, audit, root, found, set()) and not end:
                        flag = (value ^ old).bit_length() - 1
                        assert key == "flags" and (n["kind"], flag) in CLAIMS, (n["id"], n["kind"], key, old, value)
                    changes += 1
                n[key] = old
    assert kinds == set(bodies.Body.KINDS.values()) - {16} | {4, 38, 39, 48, 49}, kinds
    return changes


def source_changes(ir, files):
    """Keep the checked tree and change the source under it."""
    text = files[0].decode()
    for old, new in EDITS:
        assert len(old) == len(new) and text.count(old) >= 1, old
        changed = text.replace(old, new, 1).encode()
        audit = frontend.Interfaces(ir, None, {0: changed}, dict(enumerate(files[1:], 1)))
        # Read the declarations only. The other checks may also object.
        audit.uses = lambda: None
        audit.check()
        assert rejected(bodies.collect, audit), (old, new)


def joint_changes(audit):
    """Change several nodes in ways that agree with each other."""
    nodes = audit.nodes

    def reject(changes):
        old = [(i, dict(nodes[i])) for i, _ in changes]
        for i, values in changes:
            nodes[i].update(values)
        assert rejected(bodies.collect, audit), changes
        for i, n in old:
            nodes[i].update(n)

    [template] = [root for root, f in audit.functions.items() if f[0] == "offset"]
    [copy] = [n for n in nodes if n["kind"] == 3 and n["origin"] == template]
    x, less, more = (n["id"] for n in frontend.chain(nodes, copy["first"]))
    a, b = nodes[less]["right"], nodes[more]["right"]
    [call] = [n for n in nodes if n["kind"] == 20 and n["symbol"] == copy["symbol"]]
    receiver, first, _ = (n["id"] for n in frontend.chain(nodes, call["first"]))
    # Exchange two parameters, or a default together with its argument.
    reject([(x, {"next": more}), (more, {"next": less}), (less, {"next": -1})])
    reject([(a, {"integer": 9}), (first, {"integer": 9})])
    reject([(less, {"right": b}), (more, {"right": a})])
    # Drop the added arguments and make the call look unresolved.
    reject([(receiver, {"next": -1}), (call["id"], {"symbol": -1})])
    reject([(receiver, {"next": -1}), (call["id"], {"symbol": -1, "type_id": -1})])
    reject([(receiver, {"next": -1}), (copy["id"], {"first": x}), (x, {"next": -1})])
    # Drop the added field of a record and make it look unchecked.
    record = next(n for n in nodes if n["kind"] == 26 and spelling(audit, nodes[n["left"]]) == "Point"
                  and nodes[nodes[n["first"]]["next"]]["flags"] & bodies.DEFAULT and n["right"] == -1)
    reject([(record["first"], {"next": -1}), (record["id"], {"type_id": -1})])
    # Give two generated names one symbol.
    for wanted in ("__goose_result", "__goose_a"):
        [one, *others] = [n for n in nodes if n["kind"] in (4, 48) and spelling(audit, n).startswith(wanted)
                          and n["flags"] in (0, bodies.RESULT)][:2]
        if wanted == "__goose_a":
            others = [nodes[one["next"]]]
        [other] = others
        reject([(n["id"], {"symbol": one["symbol"]}) for n in nodes if n["symbol"] == other["symbol"]])
    # Declare a generated helper or a copy differently.
    helper = next(n for n in nodes if n["kind"] == 3 and spelling(audit, n).startswith("__goose_operation"))
    for n in (helper, copy):
        reject([(n["id"], {"flags": n["flags"] ^ bodies.EXTERN})])
        reject([(n["id"], {"left": -1})])
        reject([(n["id"], {"kind": 5})])
    # Use the body or a default of one function in another one.
    reject([(copy["id"], {"right": nodes[template]["right"]})])
    reject([(first, {"next": nodes[nodes[template]["first"]]["next"]})])
    # Start a global variable with another value, or declare it elsewhere.
    limit = audit.globals(0)[0]
    reject([(limit["right"], {"integer": 7})])
    reject([(limit["id"], {"token": limit["token"] + 1})])
    reject([(limit["id"], {"flags": limit["flags"] ^ bodies.VAR})])
    # Drop the statements after a loop that is left from the source of a for.
    [headers] = [root for root, f in audit.functions.items() if f[0] == "headers"]
    outer = nodes[nodes[nodes[nodes[headers]["right"]]["first"]]["next"]]
    assert outer["kind"] == 30
    reject([(outer["id"], {"next": -1})])
    # Keep the checker from claiming that the source has no body.
    saved = audit.bodies.pop(template)
    assert rejected(bodies.collect, audit)
    audit.bodies[template] = saved


def equivalent(audit, n, old, new):
    """Another type that means the same for this node, or that nothing reads."""
    kind, types = n["kind"], audit.types
    if old == -1 or new == -1 or kind == 49:
        # Defaults in declarations are untyped, like field order numbers.
        if kind == 11 and {old, new} == {-1, typed.VOID}:
            # A block that ends with a jump out of a loop has no value.
            return [*frontend.chain(audit.nodes, n["first"])][-1]["kind"] in (34, 35)
        return kind in (12, 49)
    if kind == 12:
        # The place converts a constant.
        return new == typed.I64
    if kind == 11:
        # A converted value may be converted inside or outside its block. A
        # constant is the same value in every type that holds it.
        *_, last = frontend.chain(audit.nodes, n["first"])
        return new == last["type_id"] or last["kind"] == 12 and new in range(typed.I32, typed.U64 + 1)
    a, b = types[old], types[new]
    borrow = a["kind"] == b["kind"] and a["kind"] in (6, 7) and a["element"] == b["element"]
    if kind == 16:
        return b["kind"] == 7 and bool(b["flags"] & typed.OPTIONAL)
    if kind == 10:
        # The declaration of several variables may name the first or all.
        return bool(n["flags"] & bodies.MULTI) and new == audit.nodes[n["right"]]["type_id"]
    if kind == 18 and n["integer"] == 49 and a["flags"] ^ b["flags"] == typed.OPTIONAL:
        # A new reference is never null, whether or not its type says so.
        return borrow
    # Reading through a const borrow is always allowed.
    return borrow and b["flags"] == a["flags"] | typed.CONST


def check_types(audit, root, copies, roots):
    types = typed.Types(audit)
    for i in roots:
        types.body(i)
    bodies.compare(audit, root, copies, set())


def type_changes(audit):
    nodes, changes, checks = audit.nodes, 0, []
    found = {root: [n["id"] for n in nodes if n["kind"] == 3 and n["origin"] == root] for root in audit.functions}
    choices = [-1, typed.VOID, typed.BOOL, typed.I32, typed.I64, typed.U8, typed.U64, typed.F64,
               *(t["id"] for t in audit.types if t["kind"] in (5, 6, 7, 8, 13) and t["id"] > 11)]
    for root, copies in found.items():
        roots = copies if nodes[root]["flags"] & bodies.GENERIC else [root, *copies]
        starts = [nodes[i][link] for i in roots for link in (("right",) if i == root else LINKS[:4])]
        checks.append((reachable(nodes, starts), check_types, (audit, root, copies, roots)))
    for n in audit.globals(0):
        checks.append(({n["id"]} | reachable(nodes, [n[k] for k in LINKS[:4]]), check_variable, (audit, n)))
    for n in nodes:
        if n["kind"] == 3 and spelling(audit, n).startswith("__goose_operation"):
            checks.append((reachable(nodes, [n["first"], n["right"]]), lambda i: typed.Types(audit).generated(i), (n["id"],)))
    for reach, check, args in checks:
        check(*args)
        for i in sorted(reach):
            n, old = nodes[i], nodes[i]["type_id"]
            for new in choices:
                if new != old and not equivalent(audit, n, old, new):
                    n["type_id"] = new
                    assert rejected(check, *args), (n["id"], n["kind"], spelling(audit, n), old, new)
                    changes += 1
            n["type_id"] = old
    return changes


def joint_type_changes(audit):
    """Consistent changes of several types or symbols, each with its own reason."""
    nodes, symbols = audit.nodes, audit.symbols

    def find(kind, name, nth=0):
        return [n for n in nodes if n["kind"] == kind and n["type_id"] != -1 and spelling(audit, n) == name][nth]

    def reject(reason, *changes):
        old = [(n, dict(n)) for n, _ in changes]
        for n, values in changes:
            n.update(values)
        try:
            typed.collect(audit)
        except ValueError as exc:
            assert reason in str(exc), (reason, exc)
        else:
            raise AssertionError(reason)
        for n, values in reversed(old):
            n.update(values)

    def variable(n, ty, **values):
        """Give a variable and all its uses another type."""
        uses = [m for m in nodes if m["kind"] == 17 and m["symbol"] == n["symbol"]]
        return [(n, {"type_id": ty, **values}), (symbols[n["symbol"]], {"type_id": ty}),
                *((m, {"type_id": ty}) for m in uses)]

    # Call another function with the same signature.
    for one, other in (("last_of", "first"), ("external_a", "external_b")):
        call, wanted = find(20, one), find(3, other)
        reject("another function", (call, {"symbol": wanted["symbol"]}))
    # Call the copy for i64 where the arguments ask for i32, and compute more widely.
    calls = [n for n in nodes if n["kind"] == 20 and spelling(audit, n) == "pick"]
    [wide] = [n for n in calls if n["type_id"] == typed.I64]
    [narrow] = [n for n in calls if n["type_id"] == typed.I32]
    reject("wrong copy", (narrow, {"symbol": wide["symbol"], "type_id": typed.I64}))
    after = find(10, "after")
    reject("follows from the parts", *variable(after, typed.I64), (nodes[after["right"]], {"type_id": typed.I64}))
    # Keep a reference where the program copies a record.
    kept = find(10, "kept")
    borrow = nodes[nodes[kept["right"]]["left"]]
    assert nodes[kept["right"]]["integer"] == 23 and borrow["kind"] == 20
    reject("instead of a copy", *variable(kept, borrow["type_id"], right=borrow["id"]))
    # Use a reference that may still be null.
    member = next(n for n in nodes if n["kind"] == 21 and spelling(audit, n) == "tag"
                  and nodes[n["left"]]["kind"] == 18 and spelling(audit, nodes[n["left"]]) == "found")
    name = nodes[nodes[member["left"]]["left"]]
    reject("wrong dereference", (name, {"type_id": symbols[name["symbol"]]["type_id"]}))
    # Reach the end of a function that has a result.
    body = nodes[find(3, "sum")["right"]]
    loop = [*frontend.chain(nodes, body["first"])][-2]
    reject("without a result", (loop, {"next": -1}), (body, {"type_id": typed.VOID}))
    # Take the initial value of a global variable from another type.
    limit = find(10, "LIMIT")
    reject("wrong declared type", *variable(limit, typed.I32))


def combinations(audit, root):
    """Give the parts of a small function every choice of integer types in turn."""
    nodes, choices = audit.nodes, (typed.I32, typed.I64, typed.U8)
    inside = [nodes[i] for i in sorted(reachable(nodes, [nodes[root]["right"]]))]
    variables = {n["symbol"] for n in inside if n["kind"] in (10, 48)}
    arrays = {audit.types[t["id"]]["element"]: t["id"] for t in audit.types
              if t["kind"] == 5 and t["array_kind"] == typed.FIXED and t["count"] == 2}
    # A variable and its uses change together, and so does a list with its elements.
    groups = [[n for n in inside if n["symbol"] == s and n["kind"] in (10, 17, 48)] + [audit.symbols[s]]
              for s in variables]
    named = {id(n) for group in groups for n in group}
    groups += [[n] for n in inside if n["kind"] in (18, 19, 22, 27, 46) and id(n) not in named]
    groups = [g for g in groups if g[0]["type_id"] in (*choices, 8) or audit.types[g[0]["type_id"]]["kind"] == 5]
    blocks = [n for n in inside if n["kind"] in (11, 12) and typed.I32 <= n["type_id"] <= typed.U64]
    lists = [n for n in inside if n["kind"] in (24, 25)]
    before = [(n, n["type_id"]) for n in (*inside, *(x for g in groups for x in g))]
    right = tuple(g[0]["type_id"] for g in groups)
    options = [tuple(arrays.get(t, -1) for t in choices) if audit.types[ty]["kind"] == 5
               else tuple({*choices, ty}) for ty in right]
    for types in itertools.product(*options):
        for inner in choices:
            if types == right:
                continue
            for group, ty in zip(groups, types):
                for n in group:
                    n["type_id"] = ty
            for n in blocks:
                n["type_id"] = inner
            for n in lists:
                n["type_id"] = arrays.get(inner, -1)
            yield types, inner
    for n, ty in before:
        n["type_id"] = ty


def width_changes(audit):
    """Accept only the compiler's choice of types for each small function."""
    tried = 0
    for root, (name, *_) in audit.functions.items():
        if spelling(audit, audit.nodes[root]) == "labels":
            break
        assert not rejected(typed.Types(audit).body, root), name
        for change in combinations(audit, root):
            assert rejected(typed.Types(audit).body, root), (name, change)
            tried += 1
        assert not rejected(typed.Types(audit).body, root), name
    return tried


def unsupported_forms(audit):
    """The compiler's choice of a type here has more conditions than the rules know."""
    bodies.collect(audit)
    tried = 0
    for root, (name, *_) in audit.functions.items():
        if not audit.nodes[root]["flags"] & bodies.GENERIC and spelling(audit, audit.nodes[root]) != "overloaded":
            assert rejected(typed.Types(audit).body, root), name
            for change in combinations(audit, root):
                assert rejected(typed.Types(audit).body, root), (name, change)
                tried += 1
    return tried


def identity_changes(audit):
    """Exchange fields, records, copies, overloads and global variables."""
    nodes, symbols = audit.nodes, audit.symbols

    def find(kind, name, nth=0):
        return [n for n in nodes if n["kind"] == kind and n["type_id"] != -1 and spelling(audit, n) == name][nth]

    def check():
        audit.written.clear()
        bodies.collect(audit)
        typed.collect(audit)

    def reject(reason, *changes):
        old = [(n, dict(n)) for n, _ in changes]
        for n, values in changes:
            n.update(values)
        try:
            check()
        except ValueError as exc:
            assert reason in str(exc), (reason, exc)
        else:
            raise AssertionError(reason)
        for n, values in reversed(old):
            n.update(values)
        check()

    # Store the values of two labels in each other's fields.
    pair, other = (nodes[find(5, name)["id"]] for name in ("Pair", "Other"))
    record = next(n for n in nodes if n["kind"] == 26 and n["type_id"] == pair["type_id"])
    x, y = frontend.chain(nodes, record["first"])
    reject("wrong field of a label", (x, {k: y[k] for k in ("token", "right")}), (y, {k: x[k] for k in ("token", "right")}),
           (record, {"right": -1}))
    # Build another record with the same labels.
    record = next(n for n in nodes if n["kind"] == 26 and n["type_id"] == other["type_id"])
    fields = [n["id"] for n in frontend.chain(nodes, pair["first"])]
    member = next(n for n in nodes if n["kind"] == 21 and spelling(audit, nodes[n["left"]]) == "q")
    kept = find(10, "q")
    reject("wrong type of a record", *((n, {"type_id": pair["type_id"]}) for n in (record, nodes[record["left"]], kept, symbols[kept["symbol"]],
                                                          nodes[member["left"]])),
           *((n, {"symbol": f}) for n, f in zip(frontend.chain(nodes, record["first"]), fields)),
           (member, {"symbol": fields[1]}))
    # Let a variable or an array alias the record that it should copy.
    optional = next(t["id"] for t in audit.types if t["kind"] == 7 and t["flags"] == typed.OPTIONAL
                    and t["element"] == pair["type_id"])
    kept = find(10, "kept")
    copy = nodes[kept["right"]]
    assert (copy["kind"], copy["integer"]) == (18, 23)
    uses = [n for n in nodes if n["kind"] == 17 and n["symbol"] == kept["symbol"]]
    call = find(20, "change")
    # Move the reference from the argument to the variable.
    borrow = nodes[call["first"]]
    assert (borrow["kind"], borrow["integer"], borrow["left"]) == (18, 49, uses[0]["id"])
    reject("borrow instead of a copy", (borrow, {"left": copy["id"], "type_id": optional, "token": copy["token"]}),
           (kept, {"type_id": optional, "right": borrow["id"]}), (symbols[kept["symbol"]], {"type_id": optional}),
           *((n, {"type_id": optional}) for n in uses), (call, {"first": uses[0]["id"]}))
    # Choose the function or copy for another width.
    for name, reason in (("chosen", "ambiguous call"), ("twice", "wrong copy")):
        one, two = (n for n in nodes if n["kind"] == 20 and n["type_id"] != -1 and spelling(audit, n) == name)
        for call, other in ((one, two), (two, one)):
            reject(reason, (call, {k: other[k] for k in ("symbol", "type_id")}))
    # Initialize global variables in another order.
    one, two = audit.globals(0)
    module = next(n for n in nodes if n["next"] == one["id"])
    reject("wrong order", (module, {"next": two["id"]}), (two, {"next": one["id"]}), (one, {"next": -1}))


def check_variable(audit, n):
    typed.Types(audit).check(n)


def conversions(audit):
    """Conversions that would change or invent a value."""
    types = typed.Types(audit)
    entry = {}
    for t in audit.types:
        entry.setdefault((t["kind"], t["element"], t["flags"]), t["id"])
    literal = next(n for n in audit.nodes if n["kind"] == 12)
    name = next(n for n in audit.nodes if n["kind"] == 17 and n["type_id"] == typed.I64)
    view, const_view = entry[6, typed.I64, 0], entry[6, typed.I64, typed.CONST]
    row = next(t["element"] for t in audit.types if t["kind"] == 7 and t["flags"] == typed.CONST | typed.OPTIONAL)
    borrows = [entry[7, row, flags] for flags in (0, typed.CONST, typed.CONST | typed.OPTIONAL)]
    for source, target, allowed in [
            (typed.I32, typed.I64, True), (typed.I64, typed.I32, False), (typed.U8, typed.I32, True),
            (typed.I32, typed.U64, False), (typed.U8, 2, False), (typed.U64, typed.I64, False),
            (typed.F64, typed.I64, False), (typed.BOOL, typed.I64, False), (typed.I64, typed.BOOL, False),
            (view, const_view, True), (const_view, view, False), (const_view, entry[6, typed.U8, typed.CONST], False),
            (borrows[0], borrows[1], True), (borrows[1], borrows[0], False), (borrows[2], borrows[1], False)]:
        assert bool(types.converts({**name, "type_id": source}, target)) == allowed, (source, target)
    for value, target, allowed in [(255, typed.U8, True), (256, typed.U8, False), (-1, typed.U8, False),
                                   (-1 << 31, typed.I32, True), (1 << 31, typed.I32, False)]:
        constant = {**literal, "type_id": typed.I64, "integer": value, "flags": 0}
        assert bool(types.converts(constant, target)) == allowed, (value, target)


def main():
    ir, files = load(TYPED)
    audit = audited(ir, files)
    bodies.collect(audit)
    counts = typed.collect(audit)
    for form in ("constant", "reference", "slice", "widened"):
        assert counts["conversion_" + form], form
    assert counts["narrowed"] and counts["builtin_calls"] and counts["const_parameters"]
    conversions(audit)
    joint_type_changes(audit)
    types = type_changes(audit)
    audit = audited(*load(WIDTHS))
    widths = width_changes(audit)
    unsupported_forms(audited(*load(UNSUPPORTED)))
    identity_changes(audit)
    ir, files = load()
    audit = audited(ir, files)
    counts = bodies.collect(audit)
    for form in ("implicit_dereferences", "implicit_returns", "types", "added_fields", "added_arguments", "copies",
                 "reordered_records", "generated_comparisons", "folded_literals", "unreachable_statements"):
        assert counts[form], form
    source_changes(ir, files)
    joint_changes(audit)
    types += type_changes(audit)
    changes = node_changes(audit)
    assert bodies.collect(audit) == counts
    print(f"Rejected {changes} changed nodes, {types} changed types, "
          f"{widths} combinations of widths and {len(EDITS)} changed expressions")


if __name__ == "__main__":
    main()
