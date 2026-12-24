"""Capture small recursive queries, bounded by a depth or by the rows, and reject calls or guards of another shape."""
import json
import subprocess

from tools import extractor
from trusted.capture import capture, limited_queries, query_bound
from trusted.contracts import condition, describe


SOURCE = """struct Node { left: i64, right: i64, kind: i32 }
struct Tree { nodes: Node[>..] }

recursive fn query(t: Tree&, node: i64, depth: i64) -> bool {
    if node < 0 || depth > 8 { return false; }
    let n = t.nodes[node];
    if n.kind == 1 {
        let m = t.nodes[n.left];
        if m.kind == 2 { return query(t, m.left, depth + 1); }
    }
    if n.kind == 3 { return query(t, n.right, depth + 1); }
    return n.kind == 4;
}
"""

ROWS = """struct Node { left: i64, right: i64, kind: i32 }
struct Tree { nodes: Node[>..] }

recursive fn query(t: Tree&, node: i64) -> bool {
    if node < 0 { return false; }
    let n = t.nodes[node];
    if n.kind == 1 { return query(t, n.left) && query(t, n.right); }
    return n.kind == 2;
}
"""

PAIR = """struct Node { left: i64, kind: i32 }
struct Tree { nodes: Node[>..] }

recursive fn query(t: Tree&, a: i64, node: i64, b: i64) -> bool {
    if node < 0 { return b > 8; }
    let n = t.nodes[node];
    if n.kind == 1 { return query(t, a, n.left, b + 1); }
    return n.left == a;
}
"""

NESTED = """struct Node { left: i64, first: i64, next: i64, kind: i32 }
struct Tree { nodes: Node[>..] }

recursive fn query(t: Tree&, a: i64, node: i64, depth: i64) -> bool {
    if a < 0 || node < 0 || depth > 8 { return false; }
    let n = t.nodes[node];
    if n.kind == 1 { return query(t, a, n.left, depth + 1); }
    var child = n.first;
    while child >= 0 { if query(t, a, child, depth + 1) { return true; } child = t.nodes[child].next; }
    return n.left == a;
}
"""

LOOP = """struct Node { left: i64, first: i64, next: i64, kind: i32 }
struct Tree { nodes: Node[>..] }

recursive fn query(t: Tree&, node: i64) -> bool {
    if node < 0 { return false; }
    let n = t.nodes[node];
    if n.kind == 1 { return true; }
    var child = n.first;
    while child >= 0 { if query(t, child) { return true; } child = t.nodes[child].next; }
    return query(t, n.left);
}
"""

CALLER = "\nfn caller(t: Tree&, node: i64) -> bool { return query(t, node, 0) || query(t, t.nodes[node].left, 0); }\n"


def conditions():
    """Bind the visited rows, and reject routes that the query cannot follow."""
    nodes, names = ["field", "t", "nodes"], ["field", "t", "names"]
    args = {"t": ("record", 0), "node": ("i64", 1), "depth": ("i64", 2), "flag": ("i32", 3)}
    for ordinal, (table, column, kind) in enumerate([
            (nodes, "kind", "i32"), (nodes, "left", "i64"), (nodes, "name", "i32"), (names, "node", "i64")]):
        args[(*table[1:], column)] = (kind, ordinal)
    args["t", "nodes"], args["t", "names"] = ("table", 0, 4), ("table", 0, 5)
    args["u", "nodes"] = ("table", 4, 4)
    left = [["==", "kind", 2], ["left", nodes]]
    name = [True, ["name", names], ["node", nodes]]
    leaf = [True, ["name", names]]
    good = ["visits", nodes, "node", "depth", 8, [left, name, leaf]]
    _, (tag, slot, field, routes, last, start, depth) = condition(good, args)
    assert (tag, slot, field, last, start, depth) == ("G.Reaches", 0, 4, 8, 1, ("Some", 2))
    yes, no = ("True",), ("False",)
    # A step can require its link to select a row.
    needed = [*good[:5], [[left[0], ["left", nodes, "required"]]]]
    assert condition(needed, args)[1][3][1][2] == ("Con", ("S.Need", 4, 1, no), ("Nil",))
    assert describe(needed) == "visits(t.nodes[node], depth <= 8, (kind == 2): left required in t.nodes)", describe(needed)
    # A caller without a depth enters the query at zero, and at no other number.
    entry = [*good[:3], 0, *good[4:]]
    assert condition(entry, args) == ("bit", ("G.Reaches", 0, 4, condition(good, args)[1][3], 8, 1, ("None",)))
    paths = []
    while routes != ("Nil",):
        _, (_, gate, steps, returns), routes = routes
        paths.append((gate, steps, returns))
    into = ("S.Step", 5, 2, yes)
    assert paths == [
        (("S.TagIs", 0, yes, 2), ("Con", ("S.Step", 4, 1, no), ("Nil",)), yes),
        (("S.Always",), ("Con", into, ("Con", ("S.Step", 4, 3, no), ("Nil",))), yes),
        (("S.Always",), ("Con", into, ("Nil",)), no)]
    wrong = [
        good[:-1], [*good, 1], [*good[:2], "flag", *good[3:]], [*good[:3], "node", *good[4:]],
        [*good[:3], 1, *good[4:]], [*good[:3], False, *good[4:]], [*good[:2], 0, *good[3:]],
        [*good[:4], 254, good[5]], [*good[:4], -1, good[5]], [*good[:4], True, good[5]],
        [*good[:5], []], [*good[:5], [[True]]], [*good[:5], [["left", nodes]]],
        [*good[:5], [[True, ["node", nodes]]]], [*good[:5], [[True, ["left"]]]],
        [*good[:5], [[["==", "node", 1], ["left", nodes]]]], [*good[:5], [[True, ["left", ["field", "t", "none"]]]]],
        [*good[:5], [[True, ["left", nodes, "optional"]]]], [*good[:5], [[True, ["left", nodes, "required", 1]]]],
        [*good[:1], "node", *good[2:]], [*good[:5], [[True, ["left", ["field", "u", "nodes"]]]]],
    ]
    # Without a depth the condition names only the start row and the routes.
    ends = ["ends", nodes, "node", good[5]]
    assert condition(ends, args) == ("bit", ("G.Ends", 0, 4, condition(good, args)[1][3], 1))
    wrong += [ends[:-1], [*ends, 1], [*ends[:2], "flag", ends[3]], [*ends[:3], []], ["ends", *good[1:]], ["visits", *ends[1:]]]
    # A route can depend on one bit, set or clear.
    flagged = lambda op, column, bit: [*ends[:3], [[[op, column, bit], ["left", nodes]]]]
    for op, gate in (("bit-set", "S.BitSet"), ("bit-clear", "S.BitClear")):
        assert condition(flagged(op, "left", 19), args)[1][3][1][1] == (gate, 1, 19)
        wrong += [flagged(op, "kind", 19), flagged(op, "left", 64)]
    # Paths through two tables, with the routes from each of them.
    tour = [*ends, [names, [[True, ["node", nodes]]]]]
    _, (tag, slot, field, other, hops, start) = condition(tour, args)
    assert (tag, slot, field, other, start) == ("G.Tours", 0, 4, 5, 1)
    found = []
    while hops != ("Nil",):
        _, (_, second, onto, (_, _, _, returns)), hops = hops
        found.append((second, onto, returns))
    assert found == [(no, no, yes), (no, no, yes), (no, yes, yes), (yes, no, yes)], found
    assert describe(tour).endswith("; from t.names: true: node in t.nodes)"), describe(tour)
    # A route that stops leaves both tables.
    stopped = [*ends, [names, [[True, ["node", nodes], "stop"]]]]
    last = condition(stopped, args)[1][4]
    while last[2] != ("Nil",):
        last = last[2]
    assert last[1][:3] == ("S.Hop", yes, no) and last[1][3][3] == no and "node in t.nodes, stop" in describe(stopped)
    back = [True, ["node", nodes]]
    wrong += [[*ends, []], [*ends, [names]], [*ends, [names, []]], [*ends, [nodes, [left]]], [*ends[:3], [left], [names, [back]]],
              [*ends, [names, [left]]], [*ends, ["node", [back]]], [*ends, [["field", "u", "nodes"], [back]]], [*tour, 1],
              [*ends[:3], [[*left, "stop"]]], [*ends, [names, [[True, "stop"]]]]]
    for expr in wrong:
        try:
            condition(expr, args)
        except ValueError:
            continue
        raise AssertionError(f"accepted {expr}")
    print("Bound 3 routes and rejected", len(wrong), "other conditions")


def check(work, compiler):
    conditions()
    source = work / "depth.goose"

    def checked(text):
        source.write_text(text)
        return subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source])

    def project(text, name="query"):
        return capture(json.loads(checked(text)), name)

    def extract(text, name="query"):
        raw = checked(text)
        ir = json.loads(raw)
        root = next(n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name)
        run = subprocess.run([*extractor.command(len(raw)), name, str(root)], input=raw, capture_output=True)
        return run.stdout.decode() if run.returncode == 0 else None

    def refuse(good, wrong):
        for name, (old, new) in wrong.items():
            text = good.replace(old, new)
            assert text != good, name
            try:
                project(text)
            except ValueError as exc:
                print("reject", name, exc)
            else:
                raise AssertionError(f"accepted {name}")

    root = project(SOURCE).evidence["functions"][0]
    assert root["slots"] and root["function"] == "query"
    inner = "query(t, m.left, depth + 1)"
    last = "    if n.kind == 3 {"
    wrong = {
        "two levels": (inner, "query(t, m.left, depth + 2)"),
        "same level": (inner, "query(t, m.left, depth)"),
        "swapped sum": (inner, "query(t, m.left, 1 + depth)"),
        "a mutable local": ("    let n =", "    var d = depth;\n    let n ="),
        "a mutable local after the nested test": (last, "    var k = n.kind;\n    if k == 3 {"),
    }
    refuse(SOURCE, wrong)
    # The statements after the nested test occur once for each of its
    # misses, and a local that they declare has one slot in all of them.
    local = SOURCE.replace(last, "    let k = n.kind;\n    if k == 3 {")
    captured = "\n".join(map(str, project(local).definitions))
    assert captured.count("G.Let{5n, G.Member{3n, 2n}") == 2 and "G.Let{6n" not in captured
    assert extract(local) is not None
    print("Captured a query with a nested test and rejected", len(wrong), "other shapes")

    # Each call reads the row at its own index, so the rows bound a path.
    captured = project(ROWS)
    root = captured.evidence["functions"][0]
    assert root["deep"]["table"] == 0 and len(root["deep"]["targets"]) == 2 and "last" not in root["deep"]
    read = "let n = t.nodes[node];"
    guard = "if node < 0 { return false; }"
    wrong = {
        "another row": (read, "let n = t.nodes[node + 1];"),
        "a mutable row": (read, "var n = t.nodes[node];"),
        "a statement before the row": (read, "let k = node; " + read),
        "a column of another row": (read, "let k = t.nodes[node + 1].kind; " + read),
        "a mutable column": (read, "var k = t.nodes[node].kind; " + read),
    }
    refuse(ROWS, wrong)
    # The extractor bounds the same calls, for a copied or a borrowed row,
    # after any guards, and for a local from a column of the row.
    others = [ROWS.replace(guard, "if node < 0 || node >= t.nodes.len { return false; }"), ROWS.replace(guard + "\n", "\n"),
              ROWS.replace("n.kind", "kind").replace("n.", "t.nodes[node].").replace(read, "let kind = t.nodes[node].kind;")]
    for text in (ROWS, ROWS.replace("let n =", "let n: const Node& ="), *others):
        assert "deep0(S.visits(S.member(v0, 0n)),v0,v1)" in extract(text) and "deep" in project(text).evidence["functions"][0]
    # The rows that count are those of the table that the query reads.
    tables = ROWS.replace("struct Tree { nodes: Node", "root struct Tree { others: Node[>..], nodes: Node")
    assert project(tables).evidence["functions"][0]["deep"]["table"] == 1
    assert "deep0(S.visits(S.member(v0, 1n)),v0,v1)" in extract(tables)
    assert "deep0(S.allowed(8n,v1),v0,v1,v2)" in extract(SOURCE)
    assert all(extract(ROWS.replace(old, new)) is None for old, new in wrong.values())
    # Up to four numbers can stand beside the record, in any order. A call
    # binds them one after another, so none may read an earlier one.
    several = PAIR.replace("query(t, a, n.left, b + 1)", "query(t, a, n.left, b + 1, c)").replace("b: i64)", "b: i64, c: i64)")
    for text, bound in [(PAIR, "v0,v1,v2,v3)"), (several, "v0,v1,v2,v3,v4)"), (SOURCE.replace("depth > 8", "depth >= 8"), "v0,v1,v2)"),
                        (SOURCE.replace(" || depth > 8", ""), "v0,v1,v2)")]:
        deep = project(text).evidence["functions"][0]["deep"]
        assert deep["table"] == 0 and "last" not in deep and f"deep0(S.visits(S.member(v0, 0n)),{bound}" in extract(text), text
    wrong = {
        "five numbers": ("b: i64)", "b: i64, c: i64, d: i64)", "b + 1)", "b + 1, c, d)"),
        "a flag beside the numbers": ("b: i64)", "b: bool)", "b > 8", "b", "b + 1)", "b)"),
        "numbers that change places": ("(t, a, n.left, b + 1)", "(t, node, n.left, a)"),
        "a row at no parameter": ("t.nodes[node]", "t.nodes[node + a]"),
    }
    for name, changes in wrong.items():
        text = PAIR
        for old, new in zip(changes[::2], changes[1::2]):
            assert old in text, name
            text = text.replace(old, new)
        try:
            project(text)
        except ValueError as exc:
            print("reject", name, exc)
        else:
            raise AssertionError(f"accepted {name}")
        # The model passes all arguments at once, so any order is right there.
        assert name == "numbers that change places" or extract(text) is None, name
    print("Captured queries with up to four numbers and rejected", len(wrong), "other shapes")
    # The same order holds for a query with a depth and a loop.
    nested = NESTED.replace("(t, a, n.left, depth + 1)", "(t, node, a, depth + 1)")
    assert nested != NESTED and "nest" in project(NESTED).evidence["functions"][0]
    try:
        project(nested)
    except ValueError as exc:
        assert "reads a slot that the call binds" in str(exc), exc
    else:
        raise AssertionError("accepted numbers that change places beside a loop")
    # With one row and a depth, a loop among the statements leaves the bound
    # to the rows. Without the loop the depth is the bound.
    text = NESTED.replace("a: i64, ", "").replace("a < 0 || ", "").replace("(t, a, ", "(t, ").replace("n.left == a", "n.kind == 2")
    loop = text[text.index("    var child"):text.index("    return n.kind")]
    for text, bound in [(text, "S.visits(S.member(v0, 0n))"), (text.replace(loop, ""), "S.allowed(8n,v1)")]:
        deep = project(text).evidence["functions"][0]["deep"]
        assert ("table" in deep) != ("last" in deep) and ("table" in deep) == ("visits" in bound)
        assert f"deep0({bound}," in extract(text), text
    # Without a call to itself, a function marked recursive needs no bound.
    call = "    if n.kind == 1 { return query(t, n.left) && query(t, n.right); }\n"
    plain = ROWS.replace(call, "")
    flat = plain.replace("nodes: Node", "nodes: i64").replace("n.kind", "n")
    for text in (plain, flat):
        assert "deep" not in project(text).evidence["functions"][0] and "deep0" not in extract(text)
    print("Captured a query bounded by its rows and rejected", len(wrong), "other shapes")

    # A loop over children counts its visits apart from the calls. Every
    # level starts it again, so both captures bound it by the same rows.
    guard = "if query(t, child) { return true; }"
    step = "child = t.nodes[child].next;"
    wrong = {
        "a call in the loop's test": ("while child >= 0 {", "while child >= 0 && !query(t, child) {"),
        "a loop without a guard": (guard + " ", ""),
        "another answer from a second guard": (guard, guard + " if query(t, t.nodes[child].left) { return false; }"),
        "an answer about the visited row": (guard, "let c = t.nodes[child]; if query(t, child) { return c.kind == 2; }"),
        "a call in the answer": (guard, "if n.kind == 2 { return query(t, n.left); }"),
        "a call in a local": (guard, "let q = query(t, child); if q { return true; }"),
        "a guard with another way out": (guard, "if query(t, child) { break; }"),
        "a cursor that a guard moves": (guard, "if query(t, child) { child = n.left; }"),
        "a second mutable local": ("    var child", "    var last = n.left;\n    var child"),
        "a loop with a statement before it": ("    while", "    let k = child;\n    while"),
    }
    refuse(LOOP, wrong)
    accepted = [name for name, (old, new) in wrong.items() if extract(LOOP.replace(old, new)) is not None]
    assert not accepted, accepted
    twice = guard + " if query(t, t.nodes[child].left) { return true; }"
    second = LOOP[LOOP.index("    var child"):LOOP.index("    return query")]
    both = LOOP.replace("    return query", second.replace("child", "other") + "    return query")
    for name, text, walks in [("one loop", LOOP, 1), ("two guards", LOOP.replace(guard, twice), 1), ("two loops", both, 2)]:
        captured = "\n".join(map(str, project(text).definitions))
        model = extract(text)
        assert captured.count("G.Walk{") == walks and f"case 1n+ +n {walks}n _:" in model, name
        assert model.count("S.visits(S.member(v0, 0n))") == walks + 1, name
    print("Captured loops over children and rejected", len(wrong), "other shapes")

    # A caller has no calls of its own to bound. Each query gets the bound
    # of a direct entry, and the extractor counts from the argument.
    for text, call, bound in [
            (SOURCE + CALLER, "S.allowed(8n,", "S.after_known(S.rows(p0), 10n)"),
            (ROWS + CALLER.replace(", 0)", ")"), "S.visits(S.member(", "1n+S.rows(p0)")]:
        captured = project(text, "caller")
        functions = captured.evidence["functions"]
        assert "deep" not in functions[0] and [f["function"] for f in functions if "deep" in f] == ["query"]
        assert extract(text, "caller").count(call) == 1
        query, = limited_queries(functions)
        calls, table = query_bound(functions[0], query)
        assert (f"1n+S.rows(p{table})" if calls is None else f"S.after_known(S.rows(p{table}), {calls}n)") == bound
    # The first column of the nodes and the first field of the record have
    # ordinal zero, which must not pass for the absence of a write.
    writes = """
fn mark(t: Tree&, node: i64) { t.nodes[node].left = 1; }
fn keep(t: Tree&, node: i64, a: bool) -> bool { mark(t, node); return a; }
fn caller(t: Tree&, node: i64) -> bool { let a = query(t, node, 0); return keep(t, node, a); }
"""
    second = "fn caller(t: Tree&, u: Tree&, node: i64) -> bool { return query(t, node, 0) || query(u, node, 0); }\n"
    number = "fn caller(t: Tree&, node: i64) -> i64 { if query(t, node, 0) { return 1; } return 0; }\n"
    callers = {name: SOURCE + text for name, text in {
        "a caller that writes": writes, "a second record": second, "a numeric answer": number}.items()}
    # A query may answer a number, but no other function can use it yet.
    count = SOURCE.replace("-> bool", "-> i64").replace("return false", "return -1").replace("return n.kind == 4", "return n.left")
    assert "deep" in project(count).evidence["functions"][0]
    callers["a query with a numeric answer"] = count + "fn caller(t: Tree&, node: i64) -> bool { return query(t, node, 0) >= 0; }\n"
    for name, text in callers.items():
        captured = project(text, "caller")
        try:
            limited_queries(captured.evidence["functions"])
        except ValueError as exc:
            assert "read-only predicate" in str(exc), exc
            print("reject", name)
        else:
            raise AssertionError(f"accepted {name}")
    print("Captured callers of both queries")
