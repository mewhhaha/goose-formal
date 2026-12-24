"""Conservative local witnesses for eliminated checks in optimized IR."""
from collections import Counter

from . import bounds, hoists, quotient
from .capture import chain, RELATIVE, require, row

PROVEN = 16384
INCLUSIVE = 1024


def collect(ir):
    nodes, types = ir["nodes"], ir["types"]
    marked = {n["id"]: n["kind"] for n in nodes if n["flags"] & PROVEN}
    full = []
    fixed = {}
    for i, kind in marked.items():
        n = row(nodes, i)
        if kind == 23 and n["right"] == n["third"] == -1 and not n["flags"] & RELATIVE:
            operand = row(nodes, n["left"])
            ty = row(types, operand["type_id"])
            if ty["kind"] in (5, 6):
                full.append(i)
        if kind == 22 and not n["flags"] & RELATIVE:
            operand, index = row(nodes, n["left"]), row(nodes, n["right"])
            if operand["type_id"] < 0:
                continue
            ty = row(types, operand["type_id"])
            if (ty["kind"] != 5 or ty["array_kind"] != 0 or ty["storage"] != 0 or
                    ty["element"] != n["type_id"] or n["type_id"] < 0 or
                    index["coerced_type"] != -1 or operand["coerced_type"] != -1):
                continue
            # The maximum is encoded in the proof. Array length itself
            # may be arbitrarily large, with a nonnegative slack witness.
            if index["kind"] == 12 and index["type_id"] == 5:
                maximum = index["integer"]
                reason = "literal"
            elif index["type_id"] == 6:
                maximum = 255
                reason = "u8"
            else:
                continue
            if 0 <= maximum <= 255 and maximum < ty["count"]:
                fixed[i] = (reason, maximum, ty["count"] - maximum - 1)

    def path(i):
        # Structural comparison uses symbol identity, including field
        # and inline-local renaming. Never use printed names or offsets.
        parts = []
        seen = set()
        while i >= 0:
            require(i not in seen, "cyclic place")
            seen.add(i)
            n = row(nodes, i)
            k = n["kind"]
            # For a name, integer is a token ordinal and changes per use.
            parts.append((k, n["symbol"], n["type_id"], n["coerced_type"],
                          None if k == 17 else n["integer"], n["flags"], n["aux"]))
            if k == 17 and n["symbol"] >= 0 or k == 12:
                return tuple(parts)
            if not (k == 21 and n["symbol"] >= 0 or k == 18 and n["integer"] == 23):
                return None
            i = n["left"]
        return None

    def key_for(n):
        if n["kind"] == 22 and not n["flags"] & RELATIVE:
            key = path(n["left"]), path(n["right"])
            if all(key) and row(nodes, n["right"])["type_id"] in range(2, 10):
                return key
        return None

    # Fallthrough facts use the same place keys and invalidation as
    # repeated checks. Paired iteration still requires an adjacent loop.
    ranges = {}
    paired = {}
    conjunctions = {}

    def length(i):
        n = row(nodes, i)
        if n["kind"] != 20 or n["type_id"] != 5 or n["symbol"] < 0 or n["first"] < 0:
            return None
        builtin = row(ir["symbols"], n["symbol"])
        arg = row(nodes, n["first"])
        if (builtin["flags"] == 65 and builtin["node"] == -1 and
                row(ir["tokens"], builtin["name_token"])["text"] == "len" and
                arg["next"] == -1 and arg["type_id"] >= 0 and
                row(types, arg["type_id"])["kind"] in (5, 6)):
            return path(arg["id"])
        return None

    def binary(n, op):
        return (n["kind"] == 19 and n["integer"] == op and n["type_id"] == 1
                and n["symbol"] == n["coerced_type"] == -1)

    def conjunction(n):
        # (i >= 0 && i < a.len) && ...a[i]...
        if not binary(n, 52):
            return
        cond = row(nodes, n["left"])
        if not binary(cond, 52):
            return
        low, high = row(nodes, cond["left"]), row(nodes, cond["right"])
        if not (binary(low, 42) and binary(high, 39) and high["aux"] == 5):
            return
        index, zero = row(nodes, low["left"]), row(nodes, low["right"])
        if (index["kind"] != 17 or index["symbol"] < 0 or index["type_id"] not in (4, 5)
                or low["aux"] != index["type_id"] or zero["type_id"] != index["type_id"]
                or index["coerced_type"] != -1 or zero["coerced_type"] != -1
                or zero["kind"] != 12 or zero["integer"] != 0):
            return
        bound = length(high["right"])
        key = path(index["id"])
        if not bound or key != path(high["left"]):
            return
        # Follow only the first operand evaluated. In b[a[i].field],
        # crossing the outer receiver is safe only for a simple place.
        expr = row(nodes, n["right"])
        seen = set()
        while True:
            require(expr["id"] not in seen, "cyclic conjunction")
            seen.add(expr["id"])
            if expr["kind"] == 22:
                if key_for(expr) == (bound, key):
                    if expr["id"] in marked:
                        conjunctions[expr["id"]] = n["id"]
                    return
                if not path(expr["left"]):
                    return
                expr = row(nodes, expr["right"])
            elif expr["kind"] == 21 or expr["kind"] == 19 and expr["symbol"] == -1:
                expr = row(nodes, expr["left"])
            else:
                return

    def exits(arm, block):
        body = row(nodes, arm)
        if body["kind"] != 11 or body["first"] < 0:
            return False
        jump = row(nodes, body["first"])
        return jump["next"] == -1 and (jump["kind"] == 33 or
                jump["kind"] == 34 and jump["symbol"] == block["id"] and block["flags"] & (1 << 25))

    def fallthrough(block, test, live):
        if (test["kind"] != 27 or test["third"] != -1 or test["next"] < 0
                or not exits(test["right"], block)):
            return
        cond = row(nodes, test["left"])
        after = row(nodes, test["next"])
        if binary(cond, 53):  # i < 0 || i >= receiver.len
            low, high = row(nodes, cond["left"]), row(nodes, cond["right"])
            if not (binary(low, 39) and binary(high, 42) and low["aux"] == high["aux"] == 5):
                return
            index, zero = row(nodes, low["left"]), row(nodes, low["right"])
            if (index["kind"] != 17 or index["type_id"] != 5 or index["symbol"] < 0 or
                    zero["kind"] != 12 or zero["integer"] != 0 or zero["type_id"] != 5 or
                    index["coerced_type"] != -1 or zero["coerced_type"] != -1):
                return
            bound = length(high["right"])
            key = path(index["id"])
            if not bound or key != path(high["left"]):
                return
            # Prefer a real check when one already dominates this point.
            live.setdefault((bound, key), (test["id"], ()))
        elif binary(cond, 38) and after["kind"] == 29:  # a.len != b.len
            a, b = length(cond["left"]), length(cond["right"])
            if not a or not b or len(a) != 1 or len(b) != 1 or a[0][0] != 17 or b[0][0] != 17:
                return
            # Top-level slice constness may differ. Only compare scalar
            # elements with a built-in operation and no implicit calls.
            x, y = row(types, a[0][2]), row(types, b[0][2])
            if (path(after["left"]) != a or x["kind"] != 6 or y["kind"] != 6
                    or x["element"] != y["element"] or x["element"] not in range(2, 10)):
                return
            bindings = list(chain(nodes, after["first"]))
            body = row(nodes, after["right"])
            if len(bindings) != 2 or body["kind"] != 11 or body["first"] < 0:
                return
            element, index = bindings
            if (index["type_id"] != 5 or element["type_id"] != x["element"] or
                    element["symbol"] == index["symbol"] or
                    any(d["kind"] != 48 or d["symbol"] < 0 or
                        row(ir["symbols"], d["symbol"])["node"] != d["id"] for d in bindings)):
                return
            # The entire loop body compares the current element to b[i].
            # A mismatch exits. No backedge can assign either slice.
            stmt = row(nodes, body["first"])
            if (stmt["kind"] != 27 or stmt["next"] != -1 or stmt["third"] != -1
                    or not exits(stmt["right"], block)):
                return
            cmp = row(nodes, stmt["left"])
            if not binary(cmp, 38):
                return
            value, expr = row(nodes, cmp["left"]), row(nodes, cmp["right"])
            key = key_for(expr)
            if (key and expr["id"] in marked and key[0] == b and value["kind"] == 17 and
                    value["type_id"] == expr["type_id"] == element["type_id"] and
                    value["symbol"] == element["symbol"] and len(key[1]) == 1 and
                    key[1][0][:3] == (17, index["symbol"], 5)):
                paired[expr["id"]] = (test["id"], after["id"])

    def counted():
        # for i in 0..a.len { ...a[i]... }. The limit is read once, so
        # nothing in the loop may change the length or the index.
        if not any(kind == 22 for kind in marked.values()):
            return {}
        checker = hoists.Check(ir)
        found = {}

        def scan(function, loop, out):
            """The marked accesses to a[i], or none if i can change."""
            limit = row(nodes, row(nodes, loop["left"])["right"])
            bound = checker.pointee(row(nodes, limit["first"])["id"])
            symbol = row(nodes, loop["first"])["symbol"]
            if bound.root is None or len(bound.fields) > 1 or path(limit["first"]) is None:
                return
            hits, pending = [], [(loop["right"], None)]
            while pending:
                i, parent = pending.pop()
                n = row(nodes, i)
                # Such code could run after the iteration.
                if n["kind"] in (3, 43, 59):
                    return
                if n["kind"] == 17 and n["symbol"] == symbol:
                    if (n["type_id"] != 5 or n["coerced_type"] != -1 or parent["kind"] == 18
                            or parent["kind"] == 45 and row(types, parent["type_id"])["kind"] == 7
                            or parent["kind"] == 36 and parent["left"] == i):
                        return
                    if parent["kind"] == 22 and parent["right"] == i and parent["id"] in marked:
                        target = checker.pointee(parent["left"])
                        if (not parent["flags"] & RELATIVE and path(parent["left"]) is not None and
                                (target.root, target.fields) == (bound.root, bound.fields)):
                            hits.append(parent["id"])
                pending.extend((c["id"], n) for c in checker.children(n))
            if not hits:
                return
            field = bound.fields[0] if bound.fields else -1
            try:
                checker.loop(function, loop["id"], bound.root, field)
            except ValueError:
                return
            for i in hits:
                out[i] = loop["id"]

        for function in nodes:
            if function["kind"] not in (3, 43) or function["right"] == -1:
                continue
            pending = [function["right"]]
            while pending:
                n = row(nodes, pending.pop())
                if n["kind"] in (3, 43):
                    continue
                pending.extend(c["id"] for c in checker.children(n))
                if n["kind"] != 29 or n["first"] < 0:
                    continue
                item, over = row(nodes, n["first"]), row(nodes, n["left"])
                if (over["kind"] != 46 or over["flags"] & INCLUSIVE or min(over["left"], over["right"]) < 0
                        or item["kind"] != 48 or item["next"] != -1 or item["type_id"] != 5
                        or item["symbol"] < 0 or row(ir["symbols"], item["symbol"])["node"] != item["id"]
                        or row(ir["symbols"], item["symbol"])["type_id"] != 5
                        # A block argument could borrow it out of our sight.
                        or row(ir["symbols"], item["symbol"])["flags"] & hoists.CAPTURE):
                    continue
                low = row(nodes, over["left"])
                if (low["kind"] == 12 and low["type_id"] == 5 and low["coerced_type"] == -1
                        and low["integer"] >= 0 and row(nodes, over["right"])["coerced_type"] == -1
                        and length(over["right"])):
                    scan(function["id"], n, found)
        return found

    hits = {}
    stores = {}
    visited = set()

    def intersect(live, other):
        # A check in just one arm cannot justify elision at the join.
        # Compare origins and the ordered list of stores, not just places.
        for key in list(live):
            if other.get(key) != live[key]:
                del live[key]

    def visit(i, live):
        if i == -1:
            return
        n = row(nodes, i)
        require(i not in visited, f"shared evaluation node {i}")
        visited.add(i)
        k = n["kind"]
        if 12 <= k <= 17 or k == 47:
            return
        if k == 11:
            for stmt in chain(nodes, n["first"]):
                visit(stmt["id"], live)
                fallthrough(n, stmt, live)
            if n["flags"] & (1 << 25):
                live.clear()
            return
        if k == 10:
            visit(n["right"], live)
            if n["first"] != -1 or n["symbol"] < 0:
                live.clear()
            else:
                for key in list(live):
                    if any(part[1] == n["symbol"] for expr in key for part in expr):
                        del live[key]
            return
        if k in (21, 45, 37) or k == 18 and n["integer"] in (21, 22, 23, 47, 48, 49):
            visit(n["left"], live)
            return
        if k in (19, 22, 36):
            if k == 19 and n["integer"] == 52:
                conjunction(n)
            visit(n["left"], live)
            short = k == 19 and n["integer"] in (52, 53)
            if short:
                bypass = live.copy()
            visit(n["right"], live)
            key = key_for(n)
            if key:
                if i not in marked:
                    live[key] = (i, ())
                elif key in live:
                    prior, writes = live[key]
                    if row(nodes, prior)["kind"] == 27:
                        if not writes:
                            ranges[i] = prior
                    elif writes:
                        stores[i] = (prior, writes)
                    else:
                        hits[i] = prior
            if k == 36:
                # A separate, conditional class. Keep only the key of
                # this very element, and name every intervening store.
                dst = row(nodes, n["left"])
                while dst["kind"] == 21:
                    dst = row(nodes, dst["left"])
                key = key_for(dst)
                prior = live.get(key)
                live.clear()
                if prior and row(nodes, prior[0])["kind"] == 22:
                    live[key] = (prior[0], (*prior[1], i))
            elif k == 19 and n["symbol"] != -1:
                live.clear()
            elif short:
                intersect(live, bypass)
            return
        if k == 27:
            visit(n["left"], live)
            other = live.copy()
            visit(n["right"], live)
            visit(n["third"], other)
            intersect(live, other)
            return
        elif k in (28, 29, 30):
            # No loop-carried or preheader facts.
            visit(n["left"], {})
            visit(n["right"], {})
        elif k == 20 and length(i):
            # The resolved len builtin on a simple place is read-only.
            visit(n["first"], live)
            return
        elif k in (33, 34, 20):
            # Inlining turns returns into breaks and moves the result
            # list to left. A nested inline body can be the result.
            for item in chain(nodes, n["left" if k == 34 else "first"]):
                visit(item["id"], live)
        # Other calls, abrupt control and unknown operations
        # terminate the region in which an earlier guard can be reused.
        live.clear()

    for n in nodes:
        if n["kind"] in (3, 43) and n["right"] != -1:
            visit(n["right"], {})
    arithmetic = quotient.collect(ir, marked, length, path, visited)
    loops = counted()
    flow = bounds.collect(ir).intersection(marked) if {22, 23} & set(marked.values()) else set()
    # A match across stores assumes that they keep the guard. The flow rule
    # checks this, so prefer its evidence.
    stores = {i: match for i, match in stores.items() if i not in flow}
    covered = set(hits) | set(stores) | set(full) | set(arithmetic)
    for group in (ranges, paired, fixed, conjunctions, loops):
        for i in covered.intersection(group):
            del group[i]
        covered.update(group)
    flow -= covered
    other = {i: k for i, k in marked.items() if i not in covered and i not in flow}
    return dict(total=len(marked), whole=full, repeats=sorted(hits.items()),
                arithmetic=sorted(arithmetic.items()),
                counted=sorted(loops.items()), flow=sorted(flow),
                conjunctions=sorted(conjunctions.items()),
                fixed=sorted(fixed.items()), ranges=sorted(ranges.items()), paired=sorted(paired.items()),
                framed=sorted(stores.items()), remaining=dict(Counter(other.values())))
