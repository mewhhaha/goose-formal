"""Identify isolated unchecked loop copies in a checked IR dump.

A copy must be a tree with no incoming references. Match its operators
inside the corresponding live loop, never by file position alone.
"""
from array import array
from collections import defaultdict

from .capture import row

EDGES = ("left", "right", "third", "first", "next")
LOOPS = {28: "while", 29: "for", 30: "loop"}


def require(ok, message):
    if not ok:
        raise ValueError(f"untyped operator: {message}")


def parents(a):
    # -1 is a root. -2 means shared or referenced outside a syntax tree.
    owner = array("i", [-1]) * len(a.nodes)
    for i, n in enumerate(a.nodes):
        require(n["id"] == i, "wrong node identity")
        for field in EDGES:
            child = n[field]
            if child == -2 and field == "next" and n["kind"] == 48:  # N_BINDING list sentinel
                continue
            if child != -1:
                require(type(child) is int and 0 <= child < len(owner), "invalid syntax edge")
                owner[child] = i if owner[child] == -1 else -2
        # Treat even an ambiguous auxiliary index as a possible reference.
        for field in ("origin", "captures", "aux"):
            if 0 <= n[field] < len(owner):
                owner[n[field]] = -2
    for table, fields in ((a.symbols, ("node",)), (a.types, ("first", "declaration", "arguments"))):
        for rec in table:
            for field in fields:
                if 0 <= rec[field] < len(owner):
                    owner[rec[field]] = -2
    return owner


def root(owner, i):
    seen = set()
    while owner[i] != -1:
        require(i not in seen and owner[i] >= 0, "shared or cyclic copy")
        seen.add(i)
        i = owner[i]
    return i


def walk(nodes, start):
    todo, seen = [start], set()
    while todo:
        i = todo.pop()
        if i >= 0 and i not in seen:
            seen.add(i)
            n = nodes[i]
            yield n
            todo.extend(n[k] for k in EDGES)


def isolated(a, owner, block):
    b = row(a.nodes, block)
    require(b["kind"] == 11 and b["next"] == -1, "expected detached block")
    for n in walk(a.nodes, block):
        require(n["kind"] >= 10 and not n["flags"] & 256 and
                all(n[k] == -1 for k in ("scope", "type_id", "symbol", "coerced_type", "origin", "captures")),
                "checked or declared node in detached block")
        require(owner[n["id"]] != -2, "external reference into copy")


def live_loops(a, tokens):
    matches = defaultdict(list)
    for fn, (index, start, end) in a.bodies.items():
        for loop in walk(a.nodes, a.nodes[fn]["right"]):
            if loop["kind"] not in LOOPS or not loop["flags"] & 256:
                continue
            block = row(a.nodes, loop["right"])
            if block["token"] not in tokens:
                continue
            pos = a.position(loop, index)
            brace = a.position(block, index)
            source = a.sources[index].tokens
            require(start <= pos < brace < end and source[pos][1] == LOOPS[loop["kind"]] and
                    source[brace][1] == "{" and block["kind"] == 11 and block["flags"] & 256 and
                    block["next"] == -1 and block["scope"] >= 0, "wrong checked loop")
            matches[block["token"]].append((fn, loop["id"], block["id"]))
    return matches


def same_operation(a, n, target, sites):
    require(n["flags"] == 0 and n["first"] == n["third"] == n["aux"] == -1, "invalid copy mode")
    require(target["flags"] & 256 and target["scope"] >= 0, "unchecked counterpart")
    if target["kind"] == 12:
        arg = row(a.nodes, n["left"])
        index = row(a.tokens, n["token"])["source"]
        pos = a.position(n, index)
        require((n["kind"], n["integer"], n["right"]) == (18, 48, -1) and
                arg["kind"] == 12 and arg["left"] == arg["right"] == -1 and
                a.position(arg, index) == pos + 1 and a.sources[index].tokens[pos][1] == "~" and
                a.sources[index].tokens[pos + 1][1] == str(arg["integer"]) and
                0 <= arg["integer"] < 1 << 31 and target["type_id"] == 4 and
                target["flags"] == 256 | (1 << 34) and target["integer"] == ~arg["integer"] and
                target["left"] == target["right"] == -1, "invalid folded complement")
        return "folded"
    require(target["id"] in sites and (n["kind"], n["integer"]) == (target["kind"], target["integer"]),
            "wrong checked operation")
    for field in ("left", "right"):
        raw, typed = n[field], target[field]
        if raw == -1 or typed == -1:
            require(raw == typed, "wrong copy arity")
        else:
            require(a.nodes[raw]["token"] == a.nodes[typed]["token"], "wrong copy operand")
    return "matched"


def check(a, projections):
    unchecked, sites = set(), set()
    operators = set()
    for label in ("shifts", "bitwise"):
        if label not in projections:
            continue
        model, inputs = projections[label]
        operators.update(model.OPS)
        other = inputs["other"]
        unchecked.update(other if label == "shifts" else (i for i, why in other if why == "unchecked"))
        sites.update(entry[0] for entry in inputs["sites"])
    # A changed operation tag must not remove the copy from the inventory.
    for n in a.nodes:
        if n["kind"] in (18, 19, 36) and n["type_id"] == -1 and n["token"] >= 0:
            t = row(a.tokens, n["token"])
            if t["source"] in a.scope and (n["kind"], t["kind"]) in operators:
                require(n["id"] in unchecked and n["integer"] == t["kind"], "wrong unchecked operation")
    if not unchecked:
        return []
    owner = parents(a)
    blocks = defaultdict(list)
    for i in sorted(unchecked):
        blocks[root(owner, i)].append(i)
    for block in blocks:
        isolated(a, owner, block)
    tokens = {a.nodes[b]["token"] for b in blocks}
    loops = live_loops(a, tokens)
    rows = []
    for block, ids in blocks.items():
        matches = loops[a.nodes[block]["token"]]
        require(len(matches) == 1, "missing or ambiguous checked loop")
        fn, loop, live = matches[0]
        by_token = defaultdict(list)
        for n in walk(a.nodes, live):
            if n["type_id"] >= 0:
                by_token[n["token"]].append(n)
        for i in ids:
            raw = row(a.nodes, i)
            hits = by_token[raw["token"]]
            require(len(hits) == 1, "missing or ambiguous checked operator")
            mode = same_operation(a, raw, hits[0], sites)
            rows.append(dict(copy=i, block=block, function=fn, loop=loop,
                             checked=hits[0]["id"], mode=mode))
    a.counts.update(detached_blocks=len(blocks), detached_operators=len(rows),
                    detached_positions=len({a.nodes[i]["token"] for i in unchecked}),
                    detached_folded=sum(r["mode"] == "folded" for r in rows))
    return rows
