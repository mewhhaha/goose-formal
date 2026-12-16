"""Nonnegative dividend witnesses in optimized signed i64 operations."""
from .capture import chain, row, require


def collect(ir, marked, length, path, visited):
    nodes, symbols = ir["nodes"], ir["symbols"]
    candidates = {}
    for i, kind in marked.items():
        if kind != 19:
            continue
        n = row(nodes, i)
        if (n["integer"] not in (24, 25) or n["symbol"] != -1 or n["coerced_type"] != -1
                or n["type_id"] != 5 or n["aux"] != 5):
            continue
        x, y = row(nodes, n["left"]), row(nodes, n["right"])
        if (x["type_id"] != 5 or y["type_id"] != 5 or x["coerced_type"] != -1
                or y["coerced_type"] != -1 or y["kind"] != 12):
            continue
        divisor = y["integer"]
        # The emitter uses a logical shift for powers of two. A
        # power-of-two remainder would need a separate mask rule.
        if 2 <= divisor <= 255:
            power = divisor & (divisor - 1) == 0
            if power and n["integer"] == 25:
                continue
            candidates[i] = ("shift" if power else "div" if n["integer"] == 24 else "mod", divisor)

    hits = {}

    def from_length(i, seen):
        require(i not in seen, "cyclic dividend")
        seen.add(i)
        n = row(nodes, i)
        if n["type_id"] != 5 or n["coerced_type"] != -1:
            return None
        if n["kind"] == 20 and length(i):
            return [i]
        if n["kind"] == 17 and n["symbol"] >= 0:
            binding = row(symbols, n["symbol"])["node"]
            if binding < 0:
                return None
            d = row(nodes, binding)
            if (d["kind"] == 10 and d["symbol"] == n["symbol"] and d["type_id"] == 5
                    and d["first"] == -1 and d["right"] >= 0 and not d["flags"] & 1):
                source = from_length(d["right"], seen)
                if source:
                    return [binding, *source]
        if i in candidates and n["integer"] == 24:
            source = from_length(n["left"], seen)
            if source:
                return [i, *source]
        return None

    for i, op in candidates.items():
        source = from_length(nodes[i]["left"], set())
        if source:
            hits[i] = (*op, "length", source)

    def comparison(n):
        if (n["kind"] != 19 or n["type_id"] != 1 or n["aux"] != 5 or n["symbol"] != -1
                or n["integer"] not in (39, 40, 42)):
            return None
        x, y = row(nodes, n["left"]), row(nodes, n["right"])
        if (x["kind"] == 17 and x["symbol"] >= 0 and y["kind"] == 12 and
                x["type_id"] == y["type_id"] == 5 and 0 <= y["integer"] < 1 << 63 and
                n["coerced_type"] == x["coerced_type"] == y["coerced_type"] == -1):
            return x["symbol"]
        return None

    def controlled(stmt):
        cond = row(nodes, stmt["left"])
        if cond["kind"] == 19 and cond["integer"] == 52 and cond["symbol"] == -1:
            # Restrict the second conjunct to an effect-free comparison.
            if comparison(row(nodes, cond["right"])) is None:
                return
            cond = row(nodes, cond["left"])
        sym = comparison(cond)
        if sym is None or cond["integer"] not in (40, 42):
            return
        origin = row(symbols, sym)["node"]
        if origin < 0:
            return
        binding = row(nodes, origin)
        if binding["kind"] not in (4, 10) or binding["symbol"] != sym or binding["type_id"] != 5:
            return
        body = row(nodes, stmt["right"])
        if body["kind"] != 11:
            return
        # The fact is local to this taken branch or current iteration.
        # Record every effect that needs a frame premise before a use.
        effects = []
        seen = set()

        def pure(i):
            require(i not in seen, "shared dividend expression")
            seen.add(i)
            n = row(nodes, i)
            if n["kind"] in (12, 17):
                return True
            if n["kind"] == 45 and n["symbol"] == -1:
                return pure(n["left"])
            if n["kind"] != 19 or n["integer"] not in (21, 24, 25) or n["symbol"] != -1:
                return False
            if not (pure(n["left"]) and pure(n["right"])):
                return False
            x = row(nodes, n["left"])
            if i in candidates and x["kind"] == 17 and x["symbol"] == sym:
                hits[i] = (*candidates[i], "guard", [stmt["id"], cond["id"], *effects])
            return True

        for action in chain(nodes, body["first"]):
            if action["kind"] == 20:
                # A call may write through an alias. Only carry an
                # immutable scalar parameter across a call.
                if binding["kind"] != 4 or binding["flags"] & 1:
                    break
                if not all(pure(arg["id"]) for arg in chain(nodes, action["first"])):
                    break
            elif action["kind"] == 36 and action["integer"] in (27, 36):
                dst = row(nodes, action["left"])
                if dst["kind"] != 17 and not (dst["kind"] == 22 and dst["type_id"] == 6 and
                        path(dst["left"]) and path(dst["right"])):
                    break
                if not pure(action["right"]) or dst["kind"] == 17 and dst["symbol"] == sym:
                    break
            else:
                break
            effects.append(action["id"])

    if candidates:
        for i in sorted(visited):
            stmt = nodes[i]
            if stmt["kind"] in (27, 28) and stmt["left"] >= 0 and stmt["right"] >= 0:
                controlled(stmt)
    return hits
