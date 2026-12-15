"""Translation checks for local rewrites of checked IR expressions.

The original-expression checker uses the pre-pass tree and assumes typed input,
initialized immutable bindings, and the pinned integer representation.
For copies it checks local rewrites given the final child expressions.
It does not certify context, reachability or bounds annotations.
"""
from collections import Counter
from fractions import Fraction
import math
import struct

from . import inlining
from .capture import TYPES, chain, require, row


def integer(ty, x, wrap=False):
    require(ty in range(2, 10), f"noninteger type {ty}")
    _, _, _, bits, unsigned = TYPES[ty]
    limit = 1 << bits
    if wrap:
        x %= limit
        if not unsigned and x >= limit // 2:
            x -= limit
    low = 0 if unsigned else -limit // 2
    require(low <= x < low + limit, f"out of range for {TYPES[ty][0]}: {x}")
    return x


def literal(n):
    x = n["integer"]
    if n["type_id"] == 9 and x < 0:
        x += 1 << 64  # Driver serializes u64 bits through an i64 field.
    return integer(n["type_id"], x)


class Evaluator:
    def __init__(self, ir):
        self.nodes = ir["nodes"]
        self.types = ir["types"]
        self.tokens = ir["tokens"]
        self.symbols = ir["symbols"]
        self.active = set()
        self.values = {}

    def evaluate(self, i):
        if i not in self.values:
            require(i not in self.active, f"cyclic initializer at {i}")
            self.active.add(i)
            try:
                self.values[i] = self.expression(row(self.nodes, i))
            finally:
                self.active.remove(i)
        return self.values[i]

    def expression(self, n):
        k, ty, op = n["kind"], n["type_id"], n["integer"]
        require(n["coerced_type"] == -1, "unexpected coercion")
        if k == 12:
            return literal(n)
        if k == 15:
            require(ty == 1 and op in (0, 1), "invalid Boolean")
            return op
        if k == 17:
            s = row(self.symbols, n["symbol"])
            d = row(self.nodes, s["node"])
            require(s["flags"] in (0, 2) and d["kind"] == 10 and d["flags"] == 256 and
                    d["symbol"] == n["symbol"] and d["type_id"] == ty == s["type_id"] and
                    d["first"] == -1, "expected immutable scalar")
            value = self.evaluate(d["right"])
            if ty == 1:
                require(row(self.nodes, d["right"])["type_id"] == 1, "wrong Boolean initializer")
                return value
            return integer(ty, value)
        if k == 20:
            # len of a direct fixed array name, with no index evaluation.
            callee = row(self.symbols, n["symbol"])
            arg = row(self.nodes, n["first"])
            array = row(self.types, arg["type_id"])
            require(ty == 5 and callee["flags"] == 65 and
                    row(self.tokens, callee["name_token"])["text"] == "len" and
                    arg["kind"] == 17 and arg["next"] == -1 and array["kind"] == 5 and
                    array["count"] >= 0, "expected fixed array length")
            return array["count"]
        left = row(self.nodes, n["left"])
        x = self.evaluate(n["left"])
        if k == 45:
            require(row(self.nodes, n["right"])["type_id"] == ty, "cast result changed")
            return integer(ty, x, bool(n["flags"] & 512))
        if k == 18 and op == 47:
            require(ty == left["type_id"] == 1, "invalid negation")
            return int(not x)
        if k == 18:
            require(left["type_id"] == ty and op in (22, 48), "unsupported unary operand")
            return integer(ty, -x if op == 22 else ~x, op == 48)
        require(k == 19, f"unsupported constant expression kind {k}")
        right = row(self.nodes, n["right"])
        if op == 52:
            require(ty == left["type_id"] == right["type_id"] == 1, "invalid conjunction")
            return x and self.evaluate(n["right"])
        y = self.evaluate(n["right"])
        pair = left["type_id"], right["type_id"]
        if op in (37, 38, 39, 41, 42):
            require(ty == 1 and (pair[0] == pair[1] or pair == (4, 5)), "invalid comparison")
            return int({37: x == y, 38: x != y, 39: x < y, 41: x <= y, 42: x >= y}[op])
        require(ty == left["type_id"] and (op in (43, 44) or ty == right["type_id"] or pair == (5, 6)),
                "wrong arithmetic type")
        if op == 24:
            require(y != 0, "division by zero")
            return integer(ty, (abs(x) // abs(y)) * (-1 if (x < 0) != (y < 0) else 1))
        if op in (43, 44):
            require(0 <= y < TYPES[ty][3], "shift count outside width")
            return integer(ty, x << y if op == 43 else x >> y, True)
        if op == 49:
            return integer(ty, x & y)
        if op == 50:
            return integer(ty, x | y)
        require(op in (21, 22, 23), f"unsupported binary opcode {op}")
        return integer(ty, {21: x + y, 22: x - y, 23: x * y}[op], ty >= 6)


def floating(nodes, bits, i):
    """Only finite, exactly representable operations in this workload."""
    n = row(nodes, i)
    k, op = n["kind"], n["integer"]
    require(n["type_id"] in (10, 11) and n["coerced_type"] == -1, "wrong float type")
    if k == 13:
        value, = struct.unpack("<d", struct.pack("<q", bits[i]))
    elif k == 18 and op == 22:
        value = -floating(nodes, bits, n["left"])
    elif k == 19 and op == 24:
        x = floating(nodes, bits, n["left"])
        y = floating(nodes, bits, n["right"])
        require(y != 0, "float division by zero")
        value = x / y
        require(Fraction(value) == Fraction(x) / Fraction(y), "inexact floating quotient")
    elif k == 45:
        require(row(nodes, n["right"])["type_id"] == n["type_id"], "wrong floating cast")
        value = floating(nodes, bits, n["left"])
    else:
        raise ValueError(f"unsupported float expression at {i}")
    require(math.isfinite(value), "nonfinite float")
    if n["type_id"] == 10:
        narrow, = struct.unpack("<f", struct.pack("<f", value))
        require(narrow == value, "inexact f32")
    return value


def copy_of(n, child, target):
    # Expression check only. The sibling link belongs to the surrounding list.
    expected = dict(child, id=n["id"], next=target["next"], token=n["token"],
                    flags=child["flags"] | (n["flags"] & 64))
    require(expected == target, "replacement differs from selected operand")


def rewrite(ev, n, p, initial, final):
    require(n["id"] == p["id"] and n["token"] == p["token"] and n["type_id"] == p["type_id"]
            and n["coerced_type"] == p["coerced_type"] == -1, "changed expression type or identity")
    k, out = n["kind"], p["kind"]
    if out in (12, 13, 15):
        require(all(p[key] == -1 for key in ("first", "left", "right", "third", "symbol", "origin", "captures")),
                "folded literal has unexpected links")
        require((n["flags"] ^ p["flags"]) & ~512 == 0, "changed literal flags")
        if out == 13:
            expected = floating(ev.nodes, initial, n["id"])
            require(struct.pack("<d", expected) == struct.pack("<q", final[n["id"]]), "wrong float bits")
            return "float"
        require((out == 15) == (p["type_id"] == 1), "wrong literal kind")
        actual = literal(p) if out == 12 else p["integer"]
        require(actual == ev.evaluate(n["id"]), "incorrect constant replacement")
        return {17: "propagation", 18: "unary", 19: "binary", 20: "length", 45: "cast"}[k]
    if k == 45:
        left = row(ev.nodes, n["left"])
        require(n["type_id"] == left["type_id"] == row(ev.nodes, n["right"])["type_id"]
                and n["type_id"] in range(2, 10), "discarded nonidentity conversion")
        copy_of(n, left, p)
        return "identity"
    if k == 19 and n["type_id"] == 1 and n["integer"] == 53:
        require(row(ev.nodes, n["left"])["type_id"] == 1 and ev.evaluate(n["left"]) == 0,
                "disjunction has non-false left operand")
        copy_of(n, row(ev.nodes, n["right"]), p)
        return "disjunction"
    raise ValueError(f"unsupported expression rewrite {k} to {out}")


def payloads(nodes, pairs):
    result = dict(pairs)
    require(len(result) == len(pairs) and set(result) == {n["id"] for n in nodes if n["kind"] == 13},
            "incorrect float payload coverage")
    return result


def callers(nodes):
    """Follow original function bodies, including stdlib and specializations."""
    result = {}
    for fn in nodes:
        if fn["kind"] not in (3, 43) or fn["right"] == -1:
            continue
        todo = [fn["right"]]
        while todo:
            i = todo.pop()
            if i == -1:
                continue
            if i in result:
                require(result[i] == fn["id"], "ambiguous inline caller")
                continue
            result[i] = fn["id"]
            node = row(nodes, i)
            if node["kind"] == 43:
                todo.append(node["next"])
                continue
            todo.extend(node[key] for key in ("first", "next", "left", "right", "third"))
    return result


def bindings(ev, after, sites, owners):
    """Check each inlined argument prefix independently of the block body."""
    output = after["nodes"]
    arities = Counter()
    seen = set()
    detached = set()
    arguments = set()
    for i in sites:
        call, block = ev.nodes[i], output[i]
        callee = row(ev.nodes, row(ev.symbols, call["symbol"])["node"])
        require(callee["kind"] in (3, 43) and callee["id"] == block["origin"]
                and block["symbol"] == call["symbol"] == callee["symbol"]
                and row(ev.nodes, call["left"])["symbol"] == call["symbol"]
                and block["flags"] == 33554688 | (call["flags"] & 64)
                and all(call[k] == block[k] for k in ("type_id", "coerced_type", "token", "scope")),
                f"wrong inline callee or result at {i}")
        params = list(chain(ev.nodes, callee["first"]))
        args = list(chain(ev.nodes, call["first"]))
        require(i in owners and len(args) == len(params), f"wrong inline arity at {i}")
        arities[len(args)] += 1
        cursor = block["first"]
        for param, arg in zip(params, args):
            temp = row(output, cursor)
            symbol = row(after["symbols"], temp["symbol"])
            require(cursor >= len(ev.nodes) and temp["kind"] == 10 and temp["flags"] == 256
                    and temp["origin"] == param["id"] and temp["right"] == arg["id"]
                    and temp["left"] == temp["first"] == temp["third"] == -1
                    and temp["type_id"] == param["type_id"] == symbol["type_id"]
                    and temp["token"] == param["token"] == symbol["name_token"]
                    and symbol["id"] >= len(ev.symbols) and symbol["id"] not in seen
                    and symbol["node"] == cursor and symbol["flags"] == 0 and symbol["owner"] == owners[i]
                    and arg["id"] not in arguments and output[arg["id"]]["next"] == -1,
                    f"wrong inline argument at {i}, parameter {param['id']}")
            arguments.add(arg["id"])
            seen.add(symbol["id"])
            if arg["next"] != -1:
                detached.add(arg["id"])
            cursor = temp["next"]
    changed = {n["id"] for n, p in zip(ev.nodes, output) if n["next"] != p["next"]}
    require(detached == changed, "unexpected sibling rewiring")
    return dict(calls=len(sites), arguments=len(arguments), detached=len(detached), arities=dict(arities))


def check(before, after, initial_bits, final_bits, copies):
    for name in ("pointer_bytes", "sources", "types", "tokens"):
        require(before[name] == after[name], f"optimizer changed {name}")
    require(before["symbols"] == after["symbols"][:len(before["symbols"])], "changed existing symbol")
    ev = Evaluator(before)
    nodes = after["nodes"]
    require(len(nodes) >= len(ev.nodes), "missing original nodes")
    initial = payloads(ev.nodes, initial_bits)
    final = payloads(nodes, final_bits)
    checked = Counter()
    outside = Counter()
    inlined = []
    changed = 0
    for i, n in enumerate(ev.nodes):
        p = row(nodes, i)
        if n["kind"] == p["kind"] == 13:
            require(initial[i] == final[i], f"changed original float value at {i}")
        if n == p:
            continue
        changed += 1
        if n["kind"] == p["kind"]:
            if n["flags"] != p["flags"]:
                require(n["kind"] in (19, 22, 23) and p["flags"] == n["flags"] | 16384,
                        f"unrecognized flag change at {i}")
                outside["bounds_flags"] += 1
            require(dict(n, next=p["next"], flags=p["flags"]) == p, f"unrecognized change at {i}")
        elif n["type_id"] == -1:
            child = row(ev.nodes, n["left"])
            require(n["kind"] == 18 and n["integer"] == 22 and child["kind"] == 12
                    and child["type_id"] == -1 and 0 <= child["integer"] < (1 << 63)
                    and p == dict(n, kind=12, left=-1, flags=256, integer=-child["integer"]),
                    "unexpected untyped rewrite")
            outside["untyped_negations"] += 1
        elif (n["kind"], p["kind"]) == (20, 11):
            inlined.append(i)
            outside["call_to_block"] += 1
        else:
            try:
                checked[rewrite(ev, n, p, initial, final)] += 1
            except ValueError as exc:
                raise ValueError(f"rewrite at node {i}: {exc}") from exc
    owners = callers(ev.nodes) if inlined else {}
    copies, source, detached, calls = inlining.check(before, after, final, copies, owners, inlined)
    later = simplify(after, source, len(ev.nodes), final, detached, calls)
    return dict(changed=changed, checked=dict(checked), outside=dict(outside),
                inline=bindings(ev, after, inlined, owners),
                copies=copies, simplifications=later,
                unlinked=unlinked(after, source, len(ev.nodes)),
                new_nodes=len(nodes) - len(ev.nodes), new_symbols=len(after["symbols"]) - len(ev.symbols))


class Local(Evaluator):
    """One rewrite at a time, conditional on its optimized dependencies."""

    def evaluate(self, i):
        n = row(self.nodes, i)
        require(n["kind"] in (12, 15), f"nonliteral dependency at {i}")
        return self.expression(n)


def bypass(nodes, start, end):
    seen = set()
    while start != end:
        n = row(nodes, start)
        require(n["kind"] == 47 and start not in seen, "skipped nonempty statement")
        seen.add(start)
        start = n["next"]


def simplify(after, source, first, bits, detached, calls):
    ev = Local(after)
    nodes = ev.nodes
    result = Counter()
    for i in range(first, len(source)):
        old = source[i]
        if old is None:
            continue
        new = inlining.snapshot(nodes, bits, i)
        if i in detached:
            require(old["next"] != -1 and new["next"] == -1, "nested argument still linked")
            result["detached"] += 1
        elif old["next"] != new["next"]:
            bypass(nodes, old["next"], new["next"])
            result["empty_links"] += 1
        old = dict(old, next=new["next"])
        if old == new or i in calls:
            continue
        k, out = old["kind"], new["kind"]
        if k in (19, 22, 23) and new == dict(old, flags=old["flags"] | 16384):
            result["unchecked_bounds"] += 1
            continue
        require(all(old[key] == new[key] for key in ("token", "type_id", "coerced_type")),
                f"changed copied expression identity at {i}")
        if out in (12, 15):
            require(k in (17, 18, 19, 45) and (old["flags"] ^ new["flags"]) & ~512 == 0
                    and all(new[key] == -1 for key in ("left", "right", "third", "first",
                                                       "origin", "symbol", "captures", "aux")),
                    f"invalid literal replacement at {i}")
            require(ev.expression(old) == ev.expression(new), f"incorrect copied constant at {i}")
            result["constants"] += 1
        elif k == 27:
            condition = row(nodes, old["left"])
            require(condition["kind"] == 15 and old["type_id"] == 0, "nonconstant branch")
            selected = old["right"] if ev.evaluate(old["left"]) else old["third"]
            if selected == -1:
                require(new == dict(old, kind=47, left=-1, right=-1, flags=256), "wrong empty branch")
            else:
                arm = row(nodes, selected)
                require(arm["kind"] in (11, 27) and arm["type_id"] in (-1, 0), "invalid arm")
                copy_of(old, dict(arm, type_id=0), new)
            result["branches"] += 1
        elif k == 19 and old["integer"] == 52:
            require(old["type_id"] == row(nodes, old["left"])["type_id"] == 1
                    and ev.evaluate(old["left"]) == 1, "conjunction has non-true left operand")
            copy_of(old, row(nodes, old["right"]), new)
            result["conjunctions"] += 1
        elif k == 11 and new == dict(old, first=new["first"]):
            bypass(nodes, old["first"], new["first"])
            result["empty_links"] += 1
        elif k == 17 and out == 16:
            # A use may have been narrowed from an optional reference.
            # Check representation only. No path or non-nullness claim.
            symbol = row(ev.symbols, old["symbol"])
            decl = row(nodes, symbol["node"])
            init = row(nodes, decl["right"])
            src = row(ev.types, init["type_id"])
            dst = row(ev.types, old["type_id"])
            require(symbol["flags"] == 0 and decl["kind"] == 10 and decl["flags"] == 256
                    and decl["symbol"] == symbol["id"] and init["kind"] == 16 and init["integer"] == 0
                    and symbol["type_id"] == decl["type_id"] == init["type_id"]
                    and src["kind"] == dst["kind"] == 7 and src["flags"] & 2
                    and src["element"] == dst["element"] and src["size"] == dst["size"] == 4,
                    "invalid null propagation")
            copy_of(old, dict(init, type_id=old["type_id"]), new)
            result["narrowed_nulls" if not dst["flags"] & 2 else "optional_nulls"] += 1
        else:
            raise ValueError(f"unrecognized copy change at {i}")
    return dict(result)


def unlinked(after, source, first):
    """Classify allocations outside copies, using only links visible in the dump."""
    nodes = after["nodes"]
    extra = {i for i in range(first, len(nodes)) if i >= len(source) or source[i] is None}
    if not extra:
        return {}
    functions = set()
    for n in nodes:
        if n["kind"] in (3, 43):
            functions.add((n["token"], n["scope"], n["right"]))
        for key in ("first", "next", "left", "right", "third", "origin", "captures"):
            require(n[key] not in extra, f"unexpected link to extra node {n[key]}")
        if n["kind"] in (34, 35):
            require(n["symbol"] not in extra, "branch to extra node")
    require(all(s["node"] not in extra for s in after["symbols"]), "declaration at extra node")
    result = Counter()
    for i in extra:
        n = row(nodes, i)
        require(all(n[k] == -1 for k in ("first", "next", "left", "third", "origin",
                                         "captures", "coerced_type", "aux")) and n["integer"] == 0,
                "unexpected extra node contents")
        if n["kind"] == 30:
            require((n["token"], n["scope"], n["right"]) in functions and n["flags"] == 256
                    and n["type_id"] == 0 and n["symbol"] == -1, "unexpected tail loop")
            result["unused_loops"] += 1
        else:
            require(n["kind"] == 48 and n["flags"] == 0 and n["type_id"] == -1
                    and n["right"] == n["scope"] == n["token"] == -1, "unexpected extra binding")
            row(after["symbols"], n["symbol"])
            result["bindings"] += 1
    return dict(result)
