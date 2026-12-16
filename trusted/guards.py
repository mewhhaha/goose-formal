"""Conservative local witnesses for eliminated checks in optimized IR."""
from collections import Counter

from .capture import chain, row, require

PROVEN = 16384
RELATIVE = (1 << 29) | (1 << 30)


def collect(ir):
    nodes, types = ir["nodes"], ir["types"]
    marked = {n["id"]: n["kind"] for n in nodes if n["flags"] & PROVEN}
    full = []
    for i, kind in marked.items():
        n = row(nodes, i)
        if kind == 23 and n["right"] == n["third"] == -1 and not n["flags"] & RELATIVE:
            operand = row(nodes, n["left"])
            ty = row(types, operand["type_id"])
            if ty["kind"] in (5, 6):
                full.append(i)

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

    hits = {}
    stores = {}
    visited = set()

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
            visit(n["left"], live)
            visit(n["right"], live)
            key = key_for(n)
            if key:
                if i not in marked:
                    live[key] = (i, ())
                elif key in live:
                    prior, writes = live[key]
                    if writes:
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
                if prior:
                    live[key] = (prior[0], (*prior[1], i))
            elif k == 19 and n["integer"] in (52, 53):
                live.clear()
            return
        if k == 27:
            visit(n["left"], live)
            visit(n["right"], live.copy())
            visit(n["third"], live.copy())
        elif k in (28, 29, 30):
            # No loop-carried or preheader facts.
            visit(n["left"], {})
            visit(n["right"], {})
        elif k in (33, 34, 20):
            for item in chain(nodes, n["first"]):
                visit(item["id"], live)
        # Calls, stores, joins, abrupt control and unknown operations
        # terminate the region in which an earlier guard can be reused.
        live.clear()

    for n in nodes:
        if n["kind"] in (3, 43) and n["right"] != -1:
            visit(n["right"], {})
    covered = set(hits) | set(stores) | set(full)
    other = {i: k for i, k in marked.items() if i not in covered}
    return dict(total=len(marked), whole=full, repeats=sorted(hits.items()),
                framed=sorted(stores.items()), remaining=dict(Counter(other.values())))
