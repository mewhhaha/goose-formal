"""Find index expressions that ordinary control flow keeps in bounds.

This walks each function of the optimized IR in evaluation order and
carries simple facts about local integers. A fact holds on every path to
a point: a join keeps only what both sides know, and a loop repeats until
its entry facts survive the body. An access that kept its check also
proves its index, for as long as those facts last.

  ("least", x, k)       x is at least k, for k of 0 or 1
  ("below", x, y, s)    x < y if s, otherwise x <= y
  ("same", h, a)        the length of a has not changed since h was set

Here x is a local that nothing borrows or captures. h is ("limit", loop),
the value that an active loop counts to, and can stand for x as well. y
is a local, a limit, or ("len", root, field) for the length of a local
array or of one field. Growing an array keeps the first two kinds.
"""
from .capture import RELATIVE, chain, require, row
from . import hoists
from .hoists import (ADDRESS, ARRAY_TYPE, ASSIGN, BINDING, BUILTIN, CALL, CAPTURE, DISPATCH, FOR, FUNCTION,
                     FUNCTION_VALUE, GLOBAL, INDEX, INERT, LOOP_NODE, MEMBER, NAME, QUERIES, REBIND, REF_TYPE,
                     SHRINK, SLICE_TYPE, UNARY, UNSAFE, VARIABLE, WHILE, Place)

BLOCK, INTEGER, BINARY, IF, RETURN, BREAK, CONTINUE = 11, 12, 19, 27, 33, 34, 35
CAST, RANGE, PATTERN, DEFER, YIELD = 45, 46, 52, 59, 62
INCLUSIVE, PROVEN = 1024, 16384
PLUS, MINUS, AND, NOT, BOTH, EITHER = 21, 22, 49, 47, 52, 53
EQ, NE, LT, GT, LE, GE = range(37, 43)
NEGATED = {EQ: NE, NE: EQ, LT: GE, GE: LT, GT: LE, LE: GT}
ADD_TO, TAKE_FROM, SET, INCREMENT, DECREMENT = 26, 27, 36, 34, 35
# Signed bits, then unsigned bits, for the integer types that fit in i64.
BITS = {2: 8, 3: 16, 4: 32, 5: 64, 6: 8, 7: 16, 8: 32}
UNSIGNED = {6, 7, 8}
# Their operands run in order and they have no effect of their own.
PLAIN = {12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 37, CAST, RANGE, 47}


class Unsupported(Exception):
    pass


def widens(source, target):
    if source == target:
        return source in BITS
    if source not in BITS or target not in (4, 5):
        return False
    return BITS[source] < BITS[target]


def cells(store, t):
    return store.cells(store.strip(t)) if t >= 0 else None


def join(states):
    # The weaker form of a fact can hold where the stronger one does not.
    states = [s | {(*f[:-1], 0) for f in s if f[0] != "same"} for s in states if s is not None]
    return frozenset.intersection(*states) if states else None


class Effects:
    """Which kinds of descriptors a function may shrink, replace or grow.

    None means that it may do anything. Writes to its own frame do not
    count, because its caller has no name for that storage.
    """

    def __init__(self, checker):
        self.checker = checker
        self.known = {}
        nodes = checker.nodes
        calls = {}
        for n in nodes:
            if n["kind"] == FUNCTION and n["right"] >= 0:
                self.known[n["id"]], calls[n["id"]] = self.local(n)
        changed = True
        while changed:
            changed = False
            for f, targets in calls.items():
                for g in targets:
                    new = self.merge(self.known[f], self.known.get(g))
                    if new != self.known[f]:
                        self.known[f], changed = new, True

    @staticmethod
    def merge(a, b):
        return None if a is None or b is None else (a[0] | b[0], a[1] | b[1])

    def local(self, function):
        c, store = self.checker, self.checker.store
        lost, grown, calls = set(), set(), set()

        def own(place):
            if not place.direct or place.root is None:
                return False
            s = row(c.symbols, place.root)
            return s["owner"] == function["id"] and not s["flags"] & (GLOBAL | CAPTURE)

        pending = [function["right"]]
        while pending:
            n = row(c.nodes, pending.pop())
            k = n["kind"]
            if k in INERT and k not in (FUNCTION, FUNCTION_VALUE):
                continue
            pending.extend(child["id"] for child in c.children(n))
            if k == ASSIGN:
                left = row(c.nodes, n["left"])
                if left["kind"] not in (NAME, MEMBER, INDEX) or n["symbol"] != -1:
                    return None, calls
                if n["integer"] == REBIND and store.kind(left["type_id"]) == REF_TYPE:
                    place, written = c.place(left["id"]), {store.key(left["type_id"])}
                else:
                    place, written = c.pointee(left["id"]), cells(store, left["type_id"])
                if not own(place):
                    if written is None:
                        return None, calls
                    lost |= written
            elif k == CALL:
                effect = builtin(c, n)
                if effect == "call":
                    if n["symbol"] < 0 or n["flags"] & DISPATCH:
                        return None, calls
                    target = row(c.symbols, n["symbol"])
                    if not target["flags"] & 1 or target["node"] < 0:
                        return None, calls
                    calls.add(target["node"])
                elif effect is None:
                    return None, calls
                elif effect not in ("read", "stop"):
                    place, shrinks, grows = effect
                    if shrinks is None:
                        return None, calls
                    if not own(place):
                        lost |= shrinks
                        grown |= grows
            elif k == UNARY and n["symbol"] != -1 or k == BINARY and n["symbol"] != -1:
                return None, calls
            elif (k == CAST and n["flags"] & UNSAFE and store.kind(n["type_id"]) == REF_TYPE or
                  k not in PLAIN and k not in (UNARY, BINARY, BLOCK, VARIABLE, IF, WHILE, FOR, LOOP_NODE,
                                               RETURN, BREAK, CONTINUE, BINDING, FUNCTION, FUNCTION_VALUE)):
                return None, calls
        return (frozenset(lost), frozenset(grown)), calls


def builtin(c, n):
    """The effect of a builtin: read, stop, or the kinds it changes."""
    s = n["symbol"]
    if s < 0 or not row(c.symbols, s)["flags"] & BUILTIN:
        return "call"
    if n["flags"] & DISPATCH:
        return None
    name = c.text(row(c.symbols, s)["name_token"])
    if name in ("abort", "exit"):
        return "stop"
    if name in QUERIES:
        return "read"
    args = list(chain(c.nodes, n["first"]))
    store = c.store
    if name == "move_from":
        t = store.strip(args[0]["type_id"])
        if store.kind(t) not in (ARRAY_TYPE, SLICE_TYPE):
            return None
        return Place(None), store.cells(row(store.types, t)["element"]), set()
    if name not in SHRINK | {"push", "append", "format"}:
        return None
    t = store.strip(args[0]["type_id"])
    if store.kind(t) != ARRAY_TYPE:
        return None
    place = c.pointee(args[0]["id"])
    if name not in SHRINK:
        return place, set(), {store.key(t)}
    inner = store.cells(row(store.types, t)["element"])
    # An element can hold the array that a fact names.
    return (place if not inner else Place(None)), None if inner is None else inner | {store.key(t)}, set()


class Flow:
    """Facts at every index expression of one function."""

    def __init__(self, checker, effects, function, results):
        self.c, self.effects, self.f, self.ok = checker, effects, function, results
        self.nodes, self.symbols = checker.nodes, checker.symbols
        self.breaks, self.continues, self.arrays = {}, {}, {}
        self.borrowed = set()
        pending = [(row(self.nodes, function)["right"], None)]
        while pending:
            i, parent = pending.pop()
            n = row(self.nodes, i)
            if n["kind"] in (DEFER, YIELD) or n["kind"] == CAST and n["flags"] & UNSAFE:
                raise Unsupported
            if n["kind"] == NAME and n["symbol"] >= 0:
                if (parent["kind"] == UNARY and parent["integer"] not in (MINUS, 48, INCREMENT, DECREMENT)
                        or checker.store.kind(n["coerced_type"]) == REF_TYPE
                        or parent["kind"] == CAST and checker.store.kind(parent["type_id"]) == REF_TYPE):
                    self.borrowed.add(n["symbol"])
            if n["kind"] not in (FUNCTION, FUNCTION_VALUE):
                pending.extend((child["id"], n) for child in checker.children(n))

    def local(self, s):
        if s < 0:
            return False
        s = row(self.symbols, s)
        return (s["type_id"] in BITS and s["owner"] == self.f and s["id"] not in self.borrowed
                and not s["flags"] & (GLOBAL | CAPTURE | BUILTIN | 1 | 16))

    def array(self, i):
        """A name for the length read through this expression, or None."""
        n = row(self.nodes, i)
        while n["kind"] in (MEMBER, UNARY):
            if n["kind"] == UNARY and n["integer"] not in (hoists.DEREF, ADDRESS):
                return None
            n = row(self.nodes, n["left"])
        place = self.c.pointee(i)
        if n["kind"] != NAME or place.root is None or len(place.fields) > 1:
            return None
        key = "len", place.root, place.fields[0] if place.fields else -1
        if key not in self.arrays:
            try:
                cells = self.c.descriptor(self.f, *key[1:])[0]
            except ValueError:
                cells = None
            self.arrays[key] = cells
        return key if self.arrays[key] else None

    def length(self, i):
        n = row(self.nodes, i)
        if n["kind"] != CALL or n["type_id"] != 5 or n["coerced_type"] != -1 or builtin(self.c, n) != "read":
            return None
        if self.c.text(row(self.symbols, n["symbol"])["name_token"]) != "len":
            return None
        return self.array(n["first"])

    # What the facts say about the value of an expression.

    def value(self, i):
        """The local behind an expression, seen through widening casts."""
        n = row(self.nodes, i)
        while (n["kind"] == CAST and n["coerced_type"] == -1 and
               widens(row(self.nodes, n["left"])["type_id"], n["type_id"])):
            n = row(self.nodes, n["left"])
        return n

    def literal(self, i):
        n = self.value(i)
        return n["integer"] if n["kind"] == INTEGER and n["type_id"] in BITS and n["coerced_type"] == -1 else None

    def least(self, i, k, facts):
        """Whether an expression is at least k, for k of 0 or 1."""
        n = self.value(i)
        if n["coerced_type"] != -1 or n["type_id"] not in BITS:
            return False
        if n["kind"] == INTEGER:
            return n["integer"] >= k
        if k == 0 and (n["type_id"] in UNSIGNED or self.length(n["id"])):
            return True
        if n["kind"] == NAME:
            return ("least", n["symbol"], k) in facts or k == 0 and ("least", n["symbol"], 1) in facts
        if n["kind"] != BINARY or n["symbol"] != -1:
            return False
        a, b = n["left"], n["right"]
        if n["integer"] == AND and k == 0:
            return n["type_id"] in (4, 5) and self.pure(a) and self.pure(b) and any(
                self.least(x, 0, facts) and row(self.nodes, x)["type_id"] == n["type_id"] for x in (a, b))
        if n["integer"] == MINUS and k == 0:
            return self.literal(b) == 1 and self.least(a, 1, facts)
        return (n["integer"] == PLUS and self.literal(b) == 1 and self.least(a, 0, facts)
                and self.room(n["type_id"], self.above(a, facts)))

    def room(self, ty, limits):
        """Whether adding one to a value of this type cannot wrap."""
        def fits(y):
            if ty == 5:
                return True
            if type(y) is int:
                return row(self.symbols, y)["type_id"] == ty
            return y[0] == "limit" and row(self.nodes, row(self.nodes, row(
                self.nodes, y[1])["left"])["right"])["type_id"] == ty
        return any(strict and fits(y) for y, strict in limits)

    def above(self, i, facts):
        """Limits y with x < y or x <= y, as pairs of y and strictness."""
        n = self.value(i)
        if n["coerced_type"] != -1:
            return set()
        if n["kind"] == NAME and self.local(n["symbol"]):
            return {(n["symbol"], False)} | {f[2:] for f in facts if f[:2] == ("below", n["symbol"])}
        a = self.length(n["id"])
        if a:
            return {(a, False)}
        if n["kind"] == BINARY and n["symbol"] == -1 and n["type_id"] in (4, 5) and self.literal(n["right"]) == 1:
            if n["integer"] == PLUS:
                limits = self.above(n["left"], facts)
                return {(y, False) for y, strict in limits if strict} if self.room(n["type_id"], limits) else set()
            if n["integer"] == MINUS and self.least(n["left"], 0, facts):
                return {(y, True) for y, _ in self.above(n["left"], facts)}
        return set()

    def inside(self, i, facts):
        n = row(self.nodes, i)
        goal = self.array(n["left"])
        if n["flags"] & RELATIVE or goal is None or not self.least(n["right"], 0, facts):
            return False
        pending, seen = list(self.above(n["right"], facts)), set()
        while pending:
            y, strict = pending.pop()
            if (y, strict) in seen:
                continue
            seen.add((y, strict))
            if y == goal and strict:
                return True
            pending.extend((f[2], strict or f[3]) for f in facts if f[:2] == ("below", y))
        return False

    def checked(self, n, facts):
        """Facts after an index that would have trapped if out of bounds."""
        a, x = self.array(n["left"]), self.value(n["right"])
        if n["flags"] & RELATIVE or x["kind"] != NAME or x["coerced_type"] != -1 or not self.local(x["symbol"]):
            return facts
        return facts | {("least", x["symbol"], 0)} | ({("below", x["symbol"], a, True)} if a else set())

    # How evaluation changes the facts.

    def forget(self, s, facts):
        """Drop what mentions a variable that now holds another value."""
        gone = lambda x: x == s or type(x) is tuple and x[0] == "len" and x[1] == s
        return frozenset(f for f in facts if not any(gone(x) for x in f[1:3 if f[0] != "least" else 2]))

    def write(self, facts, place, lost, grown=frozenset()):
        def stays(key, kinds):
            return all(self.c.apart(self.f, cell, place, kinds) for cell in self.arrays[key])
        out = set()
        for f in facts:
            key = f[2]
            if type(key) is tuple and key[0] == "len":
                if not stays(key, lost) or f[0] == "same" and not stays(key, lost | grown):
                    continue
            out.add(f)
        return frozenset(out)

    def called(self, facts, effect):
        out = set()
        for f in facts:
            key = f[2]
            if type(key) is tuple and key[0] == "len" and not (key[2] < 0 and self.c.private(self.f, key[1])):
                kinds = {kind for _, kind in self.arrays[key]}
                if effect is None or kinds & (effect[0] | (effect[1] if f[0] == "same" else frozenset())):
                    continue
            out.add(f)
        return frozenset(out)

    def store(self, s, i, facts):
        """Facts after a local takes the value of an expression."""
        n = row(self.nodes, i)
        new = set()
        if self.local(s) and n["coerced_type"] == -1 and widens(n["type_id"], row(self.symbols, s)["type_id"]):
            new = {("least", s, k) for k in (0, 1) if self.least(i, k, facts)}
            new |= {("below", s, *limit) for limit in self.above(i, facts)
                    if limit[0] != s and not (type(limit[0]) is tuple and limit[0][1] == s)}
        return self.forget(s, facts) | new

    def compare(self, op, a, b, facts):
        """Facts that hold where a comparison of two values is true."""
        if op in (GT, GE):
            op, a, b = {GT: LT, GE: LE}[op], b, a
        new = set()
        x, y = self.value(a), self.value(b)
        names = [n["kind"] == NAME and self.local(n["symbol"]) for n in (x, y)]
        for (n, named), (other, m) in (((x, names[0]), (b, y)), ((y, names[1]), (a, x))):
            if not named:
                continue
            s = n["symbol"]
            if n is x and op in (LT, LE) or op == EQ:
                new |= {("below", s, limit, strict or op == LT) for limit, strict in self.above(other, facts)
                        if limit != s}
            if n is y and op in (LT, LE) or op == EQ:
                if self.least(other, 0, facts):
                    new.add(("least", s, 0))
                if self.least(other, 0 if op == LT else 1, facts):
                    new.add(("least", s, 1))
            if op == NE and self.literal(other) == 0 and self.least(n["id"], 0, facts):
                new.add(("least", s, 1))
        return facts | new

    def pure(self, i):
        n = row(self.nodes, i)
        if n["kind"] in (INTEGER, NAME):
            return True
        if n["kind"] == CAST or n["kind"] == BINARY and n["symbol"] == -1 and n["integer"] not in (BOTH, EITHER):
            return all(self.pure(child["id"]) for child in self.c.children(n) if child["kind"] not in INERT)
        return self.length(i) is not None

    def condition(self, i, facts):
        """Facts where an expression is true, and where it is false."""
        n = row(self.nodes, i)
        if facts is None:
            return None, None
        if n["kind"] == UNARY and n["integer"] == NOT and n["symbol"] == -1:
            return self.condition(n["left"], facts)[::-1]
        if n["kind"] == BINARY and n["symbol"] == -1 and n["type_id"] == 1:
            op, a, b = n["integer"], n["left"], n["right"]
            if op in (BOTH, EITHER):
                yes, no = self.condition(a, facts)
                more = self.condition(b, yes if op == BOTH else no)
                return (more[0], join([no, more[1]])) if op == BOTH else (join([yes, more[0]]), more[1])
            facts = self.visit(b, self.visit(a, facts))
            sides = [row(self.nodes, x) for x in (a, b)]
            if (facts is not None and op in NEGATED and n["aux"] in (4, 5) and self.pure(a) and self.pure(b)
                    and all(x["coerced_type"] == -1 and widens(x["type_id"], n["aux"]) for x in sides)):
                return self.compare(op, a, b, facts), self.compare(NEGATED[op], a, b, facts)
            return facts, facts
        facts = self.visit(i, facts)
        return facts, facts

    def repeat(self, node, facts, turn):
        """Weaken the entry facts until one more turn keeps them."""
        while True:
            back, done = turn(facts)
            weaker = join([facts, back, *self.continues.get(node, [])])
            if weaker == facts:
                return join([done, *self.breaks.get(node, [])])
            facts = weaker

    def loop(self, n, facts):
        limit = "limit", n["id"]
        facts = self.visit(n["left"], facts)
        if facts is None:
            return None
        facts = self.forget(limit, facts)
        over = row(self.nodes, n["left"])
        bindings = list(chain(self.nodes, n["first"]))
        entry, turn = set(), set()
        if over["kind"] == RANGE and min(over["left"], over["right"]) >= 0:
            s = bindings[0]["symbol"]
            if (len(bindings) == 1 and self.local(s) and not over["flags"] & INCLUSIVE
                    and self.pure(over["left"]) and self.pure(over["right"])
                    and row(self.symbols, s)["type_id"] == row(self.nodes, over["right"])["type_id"]
                    == row(self.nodes, over["left"])["type_id"] and
                    row(self.nodes, over["right"])["coerced_type"] == -1):
                entry = {("below", limit, *y) for y in self.above(over["right"], facts)}
                turn = {("below", s, limit, True)}
                if self.least(over["left"], 0, facts):
                    turn.add(("least", s, 0))
        else:
            a = self.array(n["left"])
            if a and len(bindings) == 2 and self.local(bindings[1]["symbol"]):
                s = bindings[1]["symbol"]
                entry, turn = {("same", limit, a)}, {("least", s, 0)}

        def once(start):
            inner = start
            for b in bindings:
                inner = self.forget(b["symbol"], inner)
            more = set(turn)
            for f in start:
                if f[:2] == ("same", limit):
                    more.add(("below", bindings[1]["symbol"], f[2], True))
            return self.visit(n["right"], inner | more), start
        after = self.repeat(n["id"], facts | entry, once)
        return after and self.forget(limit, after)

    def visit(self, i, facts):
        """Facts after evaluating a node, or None if control leaves."""
        if i < 0 or facts is None:
            return facts
        n = row(self.nodes, i)
        k = n["kind"]
        if k in INERT:
            return facts
        if k == BLOCK:
            for child in self.c.children(n):
                facts = self.visit(child["id"], facts)
            return join([facts, *self.breaks.get(i, [])])
        if k == IF:
            yes, no = self.condition(n["left"], facts)
            return join([self.visit(n["right"], yes), self.visit(n["third"], no)])
        if k == WHILE:
            def once(start):
                yes, no = self.condition(n["left"], start)
                return self.visit(n["right"], yes), no
            return self.repeat(i, facts, once)
        if k == LOOP_NODE:
            return self.repeat(i, facts, lambda start: (self.visit(n["right"], start), None))
        if k == FOR:
            return self.loop(n, facts)
        if k == BINARY and n["symbol"] == -1 and n["integer"] in (BOTH, EITHER):
            if n["type_id"] != 1:
                raise Unsupported  # a generic body that was never checked
            return join(self.condition(i, facts))
        if k == ASSIGN:
            return self.assign(n, facts)
        if k not in PLAIN and k not in (UNARY, BINARY, CALL, VARIABLE, BINDING, RETURN, BREAK, CONTINUE):
            # The parts of any other node, such as the arms of a match,
            # may run in any order or not at all.
            for child in self.c.children(n):
                self.visit(child["id"], frozenset())
            return frozenset()
        for child in self.c.children(n):
            facts = self.visit(child["id"], facts)
        if facts is None or k in PLAIN and k != INDEX:
            return facts
        if k == INDEX:
            self.ok[i] = self.inside(i, facts)
            return facts if n["flags"] & PROVEN else self.checked(n, facts)
        if k in (RETURN, BREAK, CONTINUE):
            if k != RETURN:
                if n["symbol"] < 0:
                    raise Unsupported
                (self.breaks if k == BREAK else self.continues).setdefault(n["symbol"], []).append(facts)
            return None
        if k == VARIABLE:
            if n["symbol"] < 0:
                return frozenset()
            if n["first"] < 0 and n["right"] >= 0 and row(self.nodes, n["right"])["next"] < 0:
                return self.store(n["symbol"], n["right"], facts)
            return self.forget(n["symbol"], facts)
        if k == BINDING:
            return self.forget(n["symbol"], facts)
        if k == UNARY and n["symbol"] == -1:
            if n["integer"] in (INCREMENT, DECREMENT):
                return self.step(n["left"], PLUS if n["integer"] == INCREMENT else MINUS, 1, facts)
            return facts
        if k == BINARY and n["symbol"] == -1:
            return facts
        if k == CALL:
            effect = builtin(self.c, n)
            if effect == "read":
                return facts
            if effect == "stop":
                return None
            if effect == "call":
                target = row(self.symbols, n["symbol"]) if n["symbol"] >= 0 else None
                known = (target and not n["flags"] & DISPATCH and target["flags"] & 1 and
                         self.effects.known.get(target["node"]))
                return self.called(facts, known or None)
            if effect and effect[1] is not None:
                return self.write(facts, effect[0], effect[1], effect[2])
        return frozenset()

    def step(self, target, op, k, facts):
        """Add or take a constant in place."""
        n = row(self.nodes, target)
        if n["kind"] != NAME:
            return facts
        s = n["symbol"]
        new = set()
        if self.local(s) and k == 1:
            limits = {f[2:] for f in facts if f[:2] == ("below", s)}
            low = self.least(target, 0, facts)
            ty = row(self.symbols, s)["type_id"]
            if op == PLUS and self.room(ty, limits):
                new = {("least", s, 0), ("least", s, 1)} if low else set()
                new |= {("below", s, y, False) for y, strict in limits if strict}
            if op == MINUS and low and (ty not in UNSIGNED or ("least", s, 1) in facts):
                new = {("below", s, y, True) for y, _ in limits}
                if ("least", s, 1) in facts:
                    new.add(("least", s, 0))
        return self.forget(s, facts) | new

    def assign(self, n, facts):
        c, store = self.c, self.c.store
        left = row(self.nodes, n["left"])
        if left["kind"] not in (NAME, MEMBER, INDEX) or n["symbol"] != -1:
            self.visit(n["right"], self.visit(n["left"], facts))
            return frozenset()
        facts = self.visit(n["left"], facts)
        if facts is not None and n["integer"] in (SET, REBIND):
            # An array is built in place. If the right side jumps out, a
            # part of the new value is already there.
            written = cells(store, left["type_id"])
            facts = frozenset() if written is None else self.write(facts, c.pointee(left["id"]), written)
        facts = self.visit(n["right"], facts)
        if facts is None:
            return None
        # The store follows the right side, which can shrink the array.
        i = left
        while i["kind"] in (MEMBER, INDEX, UNARY):
            if i["kind"] == INDEX:
                self.ok[i["id"]] = self.ok[i["id"]] and self.inside(i["id"], facts)
            i = row(self.nodes, i["left"])
        ty = left["type_id"]
        if left["kind"] == NAME and self.local(left["symbol"]):
            if n["integer"] == SET:
                return self.store(left["symbol"], n["right"], facts)
            k = 1 if n["integer"] in (INCREMENT, DECREMENT) else self.literal(n["right"])
            op = {ADD_TO: PLUS, INCREMENT: PLUS, TAKE_FROM: MINUS, DECREMENT: MINUS}.get(n["integer"])
            return self.step(left["id"], op, k, facts)
        if n["integer"] == REBIND and store.kind(ty) == REF_TYPE:
            place, written = c.place(left["id"]), {store.key(ty)}
        else:
            place, written = c.pointee(left["id"]), cells(store, ty)
        if written is None:
            return frozenset()
        return self.write(facts, place, written)


def collect(ir):
    """The index expressions that are in bounds whenever control reaches them."""
    checker = hoists.Check(ir)
    effects = Effects(checker)
    found = {}
    for n in ir["nodes"]:
        if n["kind"] in (FUNCTION, FUNCTION_VALUE) and n["right"] >= 0:
            results = {}
            try:
                Flow(checker, effects, n["id"], results).visit(n["right"], frozenset())
            except Unsupported:
                continue
            found.update(results)
    return {i for i, ok in found.items() if ok}
