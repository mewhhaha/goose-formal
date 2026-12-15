"""Validate the IR copied by opt_try_inline, before caller-specific rewrites.

The reference is the optimized callee, not its pre-optimization source.
Bounds annotations are accounted for separately. Only the fields exposed
by driver_ir, plus the raw float bits, are in this relation.
"""
from collections import Counter

from .capture import chain, require, row


def correspondence(nodes, bits, fn, block, fresh, root, stats):
    """Match every child and sibling, then use the bijection for forward references."""
    pairs = []
    targets = {fn["right"]: block["id"]}
    start = min(fresh)
    pending = [(fn["right"], root)]
    while pending:
        src, dst = pending.pop()
        require(src < start and dst in fresh, f"invalid clone edge {src} -> {dst}")
        old = row(nodes, src)
        new = fresh.pop(dst)
        kind = old["kind"]
        if kind == 33:
            require(old["symbol"] == fn["symbol"] and old["left"] == -1, "unexpected return")
            old = dict(old, kind=34, left=old["first"], first=-1, symbol=block["id"])
            stats["returns"] += 1
        elif kind in (11, 28, 29, 30) and dst != root:
            require(src not in targets, "ambiguous branch label")
            targets[src] = dst
        elif kind == 13:
            old = snapshot(nodes, bits, src)
        require(old["kind"] == new["kind"], f"changed copied node kind at {dst}")
        if old["flags"] != new["flags"]:
            require(kind in (19, 22, 23) and old["flags"] ^ new["flags"] == 16384,
                    f"changed copied flags at {dst}")
            old = dict(old, flags=new["flags"])
            stats["bounds_differences"] += 1
        expected = dict(old, id=dst)
        for key in ("first", "left", "right", "third", "next"):
            # A record's right link refers to its declaration outside the expression.
            if kind == 26 and key == "right":
                continue
            if old[key] != -1:
                pending.append((old[key], new[key]))
                expected[key] = new[key]
        pairs.append((src, kind, expected, new))
    # life_clone_provenance also allocates detached binding records.
    for n in fresh.values():
        require(n["kind"] == 48 and n["token"] == -1 and n["next"] == -2
                and all(n[k] == -1 for k in ("left", "first", "right", "third")),
                "unaccounted node in inline span")
        stats["detached_provenance"] += 1
    return pairs, targets


def check_body(nodes, symbols, bits, fn, block, fresh, root, names, owner, seen, stats):
    pairs, labels = correspondence(nodes, bits, fn, block, fresh, root, stats)
    for src, kind, expected, new in pairs:
        if kind not in (10, 48):
            continue
        old_id = expected["symbol"]
        if old_id < 0 or old_id >= len(symbols):
            continue
        original = row(symbols, old_id)
        if original["node"] != src:
            continue
        local = row(symbols, new["symbol"])
        require(old_id not in names and local["id"] not in seen and
                local == dict(original, id=local["id"], owner=owner, scope=-2, node=new["id"],
                              flags=original["flags"] & ~(2 | 4 | 128)), "wrong local clone")
        names[old_id] = local["id"]
        seen.add(local["id"])
        stats["locals"] += 1
    for src, kind, expected, new in pairs:
        old_id = expected["symbol"]
        if kind in (10, 17) or (kind == 48 and 0 <= old_id < len(symbols) and symbols[old_id]["node"] == src):
            expected["symbol"] = names.get(old_id, old_id)
        if kind in (34, 35):
            require(old_id in labels, "external branch target")
            expected["symbol"] = labels[old_id]
            stats["branches"] += 1
        require(expected == new, f"copy differs at node {new['id']}")
    stats["body_nodes"] += len(pairs)


def snapshot(nodes, bits, i):
    return dict(nodes[i], integer=bits[i]) if i in bits else nodes[i]


def check(before, after, bits, copies, owners, sites):
    nodes, symbols = after["nodes"], after["symbols"]
    # Later events can target calls made by an earlier copy. The final IR
    # already contains their replacements, so keep the original calls here.
    source = before["nodes"].copy()
    seen = set(range(len(before["symbols"])))
    calls = set()
    detached = set()
    stats = Counter()
    for block, span in copies:
        site = block["id"]
        call = row(source, site)
        require(len(span) >= 2, "truncated inline span")
        start = span[0]["id"]
        require(start + len(span) <= len(nodes), "copy span past final IR")
        require(span[0] == dict(block, id=start, next=-1, flags=33554688),
                "wrong allocated block")
        require(site in owners and site not in calls and start >= len(source), "invalid copy site")
        calls.add(site)
        owner = owners[site]
        fn = row(nodes, row(symbols, call["symbol"])["node"])
        require(call["kind"] == 20 and fn["kind"] in (3, 43) and fn["symbol"] == call["symbol"]
                and row(source, call["left"])["symbol"] == fn["symbol"]
                and block == dict(call, kind=11, left=-1, first=block["first"], origin=fn["id"],
                                  flags=33554688 | (call["flags"] & 64))
                and nodes[site] == dict(block, next=nodes[site]["next"]), f"wrong block at {site}")
        source.extend([None] * (start - len(source)))
        for item in span:
            require(item["id"] == len(source), "noncontiguous copy span")
            source.append(item)
            if item["kind"] == 20:
                owners[item["id"]] = owner
        stats["allocations"] += len(span)
        stats["nested" if site >= len(before["nodes"]) else "original"] += 1
        params = list(chain(nodes, fn["first"]))
        args = list(chain(source, call["first"]))
        require(len(params) == len(args) and len(span) >= len(params) + 2, "wrong copied arity")
        if site >= len(before["nodes"]):
            detached.update(arg["id"] for arg in args[:-1])
        names = {}
        cursor = block["first"]
        for param, arg, temp in zip(params, args, span[1:]):
            local = row(symbols, temp["symbol"])
            require(temp["id"] == cursor and temp["kind"] == 10 and temp["flags"] == 256
                    and temp["left"] == temp["first"] == temp["third"] == -1
                    and temp["origin"] == param["id"] and temp["right"] == arg["id"]
                    and temp["token"] == param["token"] == local["name_token"]
                    and temp["type_id"] == param["type_id"] == local["type_id"]
                    and temp["scope"] == block["scope"] and param["symbol"] not in names
                    and local["id"] not in seen and local["owner"] == owner
                    and local["node"] == cursor and local["flags"] == 0 and local["scope"] == -2,
                    f"wrong temporary at {cursor}")
            seen.add(local["id"])
            names[param["symbol"]] = local["id"]
            cursor = temp["next"]
            stats["parameters"] += 1
        body = span[1 + len(params):]
        require(body[0]["first"] == cursor and body[0]["kind"] == 11, "wrong body entry")
        fresh = {n["id"]: n for n in body}
        check_body(nodes, symbols, bits, fn, block, fresh, body[0]["id"], names, owner, seen, stats)
        if all(n == snapshot(nodes, bits, n["id"]) for n in span[1:]):
            stats["unchanged_spans"] += 1
    require({i for i in calls if i < len(before["nodes"])} == set(sites), "missing original copy")
    require(len(seen) == len(symbols), "unaccounted new symbols")
    return dict(stats), source, detached, calls
