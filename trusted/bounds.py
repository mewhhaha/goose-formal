"""Find indices and slices that ordinary control flow keeps in bounds.

This walks each function of the optimized IR in evaluation order and
carries simple facts about local integers. A fact holds on every path to
a point: a join keeps only what both sides know, and a loop repeats until
its entry facts survive the body. An access that kept its check also
proves its index, for as long as those facts last.

  ("least", x, k)       x is at least k, for k of 0 or 1
  ("below", x, y, s)    x < y if s, otherwise x <= y
  ("same", h, a)        the length of a has not changed since h was set
  ("size", a, n)        a has at least n elements
  ("most", x, n)        x is at most the number n

Here x is a local that nothing borrows or captures, or ("field", root, f),
a number inside a local record of that kind or behind a local reference to
a record. Any write that could reach the field by another name drops the
facts about it behind a reference. h is ("limit", loop),
the value that an active loop counts to, and can stand for x as well. a
is ("len", root, field), the length of an array or of one field of a
record, in a local or a global variable. Workers have their own globals.
y is a local, a limit or a length, and x can be a length too. Growing an
array keeps its size and what is below its length.

Facts describe the state after a whole expression has run. They say
something about an operand only if everything that runs after it is pure.
"""
from functools import lru_cache
from itertools import count

from .capture import RELATIVE, chain, output_bytes, require, row
from . import hoists
from .hoists import (ADDRESS, ARRAY_TYPE, ASSIGN, BINDING, BUILTIN, CALL, CAPTURE, DISPATCH, FOR, FUNCTION,
                     FUNCTION_VALUE, GLOBAL, INDEX, INERT, LOOP_NODE, MEMBER, NAME, QUERIES, REBIND, REF_TYPE,
                     SHRINK, SLICE_TYPE, UNARY, UNSAFE, VARIABLE, WHILE, Place)

BLOCK, INTEGER, PART, FILL, BINARY, IF, RETURN, BREAK, CONTINUE = 11, 12, 23, 25, 19, 27, 33, 34, 35
TEXT, LIST, CAST, RANGE, PATTERN, DEFER, YIELD = 14, 24, 45, 46, 52, 59, 62
INCLUSIVE, DEFAULT, PROVEN = 1024, 1 << 24, 16384
PLUS, MINUS, TIMES, REMAINDER, RIGHT, AND, NOT, BOTH, EITHER = 21, 22, 23, 25, 44, 49, 47, 52, 53
EQ, NE, LT, GT, LE, GE = range(37, 43)
NEGATED = {EQ: NE, NE: EQ, LT: GE, GE: LT, GT: LE, LE: GT}
ADD_TO, TAKE_FROM, SET, INCREMENT, DECREMENT = 26, 27, 36, 34, 35
# Signed bits, then unsigned bits, for the integer types that fit in i64.
BITS = {2: 8, 3: 16, 4: 32, 5: 64, 6: 8, 7: 16, 8: 32}
UNSIGNED = {6, 7, 8}
U64 = 9
# Type kinds of truth values, integers and floating point numbers.
NUMBERS = {2, 3, 4}
VOID, RECORD, CALLABLE = 1, 8, 10
# No array has more elements. Wasm32 keeps lengths in 32 bits.
LONGEST = 1 << 62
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


class Fields:
    """Which numbers in records a write can change, whatever it is called.

    A number in a record is known by its field. A write changes the field
    that it names and every field inside the value, also those in arrays
    that the value owns. An element of an array or the target of a
    reference to a number can be a field too, of a number of its kind. A
    byte can belong to any number. ANY stands for everything.
    """

    ANY = "any"

    def __init__(self, checker):
        self.c, self.store, self.known = checker, checker.store, {}

    def kind(self, t):
        t = row(self.store.types, t)
        return t["kind"], t["count"]

    def inside(self, t):
        """Every field of a value of this type."""
        if t not in self.known:
            found, seen, pending = set(), set(), [t]
            while pending:
                t_ = pending.pop()
                if t_ in seen:
                    continue
                seen.add(t_)
                n = row(self.store.types, t_) if t_ >= 0 else None
                k = n["kind"] if n else -1
                if k == ARRAY_TYPE:
                    pending.append(n["element"])
                elif k in (RECORD, 9, 13):
                    for f in chain(self.c.nodes, n["first"]):
                        found.add(f["id"])
                        # Some variants of an enum hold nothing.
                        if f["type_id"] >= 0:
                            pending.append(f["type_id"])
                elif k not in (*NUMBERS, SLICE_TYPE, REF_TYPE, CALLABLE, VOID):
                    found.add(self.ANY)
            self.known[t] = frozenset(found)
        return self.known[t]

    def value(self, t):
        """What a write to an element or through a reference can change."""
        t = self.store.strip(t)
        return self.inside(t) | ({self.kind(t)} if self.store.kind(t) in NUMBERS else set())

    def write(self, i, rebinds=False):
        """What an assignment to this expression can change."""
        n = row(self.c.nodes, i)
        if rebinds:
            return frozenset()
        if n["kind"] == MEMBER and self.store.kind(n["type_id"]) != REF_TYPE:
            if n["symbol"] < 0 or row(self.c.nodes, n["symbol"])["kind"] != 6:
                return frozenset({self.ANY})
            return self.inside(n["type_id"]) | {n["symbol"]}
        if n["kind"] == NAME and n["symbol"] >= 0 and self.store.kind(
                row(self.c.symbols, n["symbol"])["type_id"]) != REF_TYPE:
            return self.inside(n["type_id"])
        return self.value(n["type_id"])

    def changes(self, touched, field):
        t = row(self.c.nodes, field)["type_id"]
        return bool(touched & {self.ANY, field, self.kind(t), (3, 8)})


def cells(store, t):
    return store.cells(store.strip(t)) if t >= 0 else None


@lru_cache(1024)
def upper(facts):
    """The facts that give or use an upper limit, by their first name."""
    found = {}
    for f in facts:
        if f[0] in ("below", "most"):
            found.setdefault(f[1], []).append(f)
    return found


@lru_cache(1024)
def counts(facts):
    """How many elements each array has at least."""
    found = {}
    for f in facts:
        if f[0] == "size":
            found[f[1]] = max(f[2], found.get(f[1], 0))
        elif f[0] == "below" and (("least", f[1], 1) in facts or f[3] and ("least", f[1], 0) in facts):
            found[f[2]] = max(1, found.get(f[2], 0))
    return found


def size(a, facts):
    return counts(facts).get(a, 0)


def sized(a, n, facts):
    """Facts with a new lower limit for the size of an array."""
    if n <= size(a, facts):
        return facts
    return frozenset(f for f in facts if f[:2] != ("size", a)) | {("size", a, n)}


@lru_cache(1024)
def highest(facts):
    """What `most` found out for the same facts."""
    return {}


def most(x, facts, seen=()):
    """The largest value that a variable, limit or length can have."""
    if not seen:
        found = highest(facts)
        if x not in found:
            found[x] = search(x, facts, ())
        return found[x]
    return search(x, facts, seen)


def search(x, facts, seen):
    known = []
    for f in upper(facts).get(x, ()):
        if f[0] == "most":
            known.append(f[2])
        elif f[2] not in seen:
            n = most(f[2], facts, (*seen, x))
            if n is None and type(f[2]) is tuple and f[2][0] == "len":
                n = LONGEST
            if n is not None:
                known.append(n - f[3])
    return min(known, default=None)


def reached(limits, facts):
    """These limits and the lengths that they stay below in turn."""
    found, pending = set(limits), list(limits)
    while pending:
        y, strict = pending.pop()
        for f in upper(facts).get(y, ()):
            if f[0] == "below" and (new := (f[2], strict or f[3])) not in found:
                found.add(new)
                pending.append(new)
    return {(y, strict) for y, strict in found
            if (y, strict) in limits or type(y) is tuple and y[0] == "len"}


def capped(x, n, facts):
    """Facts with a new upper limit for a variable."""
    # A limit that follows from others is kept as well, since it can outlive them.
    if n is None or any(f[0] == "most" and f[2] <= n for f in upper(facts).get(x, ())):
        return facts
    return frozenset(f for f in facts if f[:2] != ("most", x)) | {("most", x, n)}


def join(states):
    states = [s for s in states if s is not None]
    if not states:
        return None
    if all(s == states[0] for s in states):
        return states[0]
    arrays = {y for s in states for f in s for y in f[1:3] if type(y) is tuple and y[0] == "len"}
    least = {("size", a, min(size(a, s) for s in states)) for a in arrays}
    # The weaker form of a fact can hold where the stronger one does not.
    caps = {f[1]: [most(f[1], s) for s in states] for s in states for f in s if f[0] == "most"}
    caps = {("most", x, max(limits)) for x, limits in caps.items() if None not in limits}
    # A negative number is below every length.
    lows = {f for s in states for f in s if f[0] == "below" and type(f[2]) is tuple and f[2][0] == "len"
            and all(f in t or (*f[:3], True) in t or (most(f[1], t) or 0) < 0 for t in states)}
    rest = [{f for f in s if f[0] not in ("size", "most")} |
            {(*f[:-1], 0) for f in s if f[0] in ("least", "below")} for s in states]
    return frozenset(set.intersection(*rest)) | {f for f in least if f[2]} | caps | lows


def lengths(f):
    """The lengths that a fact names, and those that must not grow."""
    names = {"least": (), "most": (), "below": f[1:3], "same": f[2:3], "size": f[1:2]}[f[0]]
    names = {y for y in names if type(y) is tuple and y[0] == "len"}
    return names, names & {f[2] if f[0] == "same" else f[1]} if f[0] != "size" else set()


class Effects:
    """Which kinds of descriptors a function may shrink, replace or grow,
    and which numbers in records it may change.

    None means that it may do anything. Writes to its own frame do not
    count, because its caller has no name for that storage.
    """

    def __init__(self, checker):
        self.checker = checker
        self.fields = Fields(checker)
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
        return None if a is None or b is None else tuple(x | y for x, y in zip(a, b, strict=True))

    def local(self, function):
        c, store = self.checker, self.checker.store
        lost, grown, touched, calls = set(), set(), set(), set()

        def own(place):
            if not place.direct or place.root is None:
                return False
            s = row(c.symbols, place.root)
            return s["owner"] == function["id"] and not s["flags"] & (GLOBAL | CAPTURE)

        pending, own_nodes, exits = [function["right"]], set(), []
        while pending:
            n = row(c.nodes, pending.pop())
            own_nodes.add(n["id"])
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
                    touched |= self.fields.write(left["id"], n["integer"] == REBIND)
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
                        touched |= changed(self.fields, c, n)
            elif k in (RETURN, BREAK):
                exits.append(n)
            elif k == UNARY and n["symbol"] != -1 or k == BINARY and n["symbol"] != -1:
                return None, calls
            elif k == UNARY and n["integer"] in (INCREMENT, DECREMENT):
                if not own(c.pointee(n["left"])):
                    touched |= self.fields.write(n["left"])
            elif (k == CAST and n["flags"] & UNSAFE and store.kind(n["type_id"]) == REF_TYPE or
                  k not in PLAIN and k not in (UNARY, BINARY, BLOCK, VARIABLE, IF, WHILE, FOR, LOOP_NODE,
                                               RETURN, BREAK, CONTINUE, BINDING, FUNCTION, FUNCTION_VALUE)):
                return None, calls
        if not all(stays(c, function["id"], own_nodes, n) for n in exits):
            return None, calls  # builds a value that another function wants
        return (frozenset(lost), frozenset(grown), frozenset(touched)), calls


def stays(c, function, own, n):
    """Whether `return` or `break` gives its values to a place that the
    function knows, and not to a caller or an enclosing block."""
    values = list(chain(c.nodes, n["first"])) + (list(chain(c.nodes, n["left"])) if n["kind"] == BREAK else [])
    if all(x["type_id"] in BITS and x["coerced_type"] == -1 for x in values):
        return True
    if n["kind"] == BREAK:
        return n["symbol"] in own
    return n["symbol"] >= 0 and row(c.symbols, n["symbol"])["node"] == function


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


def changed(fields, c, n):
    """Which numbers in records a builtin with an effect may change."""
    args = list(chain(c.nodes, n["first"]))
    t = row(c.store.types, c.store.strip(args[0]["type_id"]))["element"]
    # A new element lies where no reference leads yet.
    fresh = c.text(row(c.symbols, n["symbol"])["name_token"]) in ("push", "append", "format")
    return fields.inside(t) if fresh else fields.value(t)


class Flow:
    """Facts at every index and slice of one function."""

    def __init__(self, checker, effects, function, results):
        self.c, self.effects, self.f, self.ok = checker, effects, function, results
        self.nodes, self.symbols = checker.nodes, checker.symbols
        self.breaks, self.continues, self.arrays = {}, {}, {}
        self.borrowed, self.building = set(), []
        self.inner = set()
        self.fields = effects.fields
        # Fields of the values that are being built, see `building`.
        self.unsettled = []
        # The result is built where the caller wants it, which can be a
        # variable that this function also reaches by another name.
        t = row(self.nodes, function)["type_id"]
        t = row(checker.store.types, t)["element"] if checker.store.kind(t) == CALLABLE else -1
        if checker.store.kind(t) != VOID:
            self.building.append((Place(None), cells(checker.store, t)))
            self.unsettled.append(self.fields.inside(t))
        pending = [(row(self.nodes, function)["right"], None)]
        while pending:
            i, parent = pending.pop()
            n = row(self.nodes, i)
            self.inner.add(i)
            if n["kind"] in (DEFER, YIELD) or n["kind"] == CAST and n["flags"] & UNSAFE and not all(
                    checker.store.kind(row(self.nodes, x)["type_id"]) in NUMBERS for x in (i, n["left"])):
                raise Unsupported
            if n["kind"] == NAME and n["symbol"] >= 0:
                if (parent["kind"] == UNARY and parent["integer"] not in (MINUS, 48, INCREMENT, DECREMENT)
                        or checker.store.kind(n["coerced_type"]) == REF_TYPE
                        or parent["kind"] == CAST and checker.store.kind(parent["type_id"]) == REF_TYPE):
                    self.borrowed.add(n["symbol"])
            elif (n["kind"] in (MEMBER, INDEX) and parent is not None and
                  (parent["kind"] == UNARY and parent["integer"] == ADDRESS
                   or checker.store.kind(n["coerced_type"]) == REF_TYPE
                   or parent["kind"] == CAST and checker.store.kind(parent["type_id"]) == REF_TYPE)):
                self.borrowed.add(checker.place(i).root)
            if n["kind"] not in (FUNCTION, FUNCTION_VALUE):
                pending.extend((child["id"], n) for child in checker.children(n))

    def own(self, s):
        s = row(self.symbols, s)
        return (s["owner"] == self.f and s["id"] not in self.borrowed
                and not s["flags"] & (GLOBAL | CAPTURE | BUILTIN | 1 | 16))

    def type_of(self, s):
        return row(self.symbols, s)["type_id"]

    def type(self, x):
        return row(self.nodes, x[2])["type_id"] if type(x) is tuple else row(self.symbols, x)["type_id"]

    def local(self, s):
        return s >= 0 and self.type(s) in BITS and self.own(s)

    def held(self, n):
        """A number in a record behind a local reference, or None."""
        if n["kind"] != MEMBER or n["flags"] & RELATIVE or n["type_id"] not in BITS or n["symbol"] < 0:
            return None
        root = row(self.nodes, n["left"])
        if root["kind"] == UNARY and root["integer"] == hoists.DEREF and root["coerced_type"] == -1:
            root = row(self.nodes, root["left"])
        field = row(self.nodes, n["symbol"])
        if (root["kind"] != NAME or root["symbol"] < 0 or root["coerced_type"] != -1
                or (field["kind"], field["type_id"]) != (6, n["type_id"])
                or any(self.fields.changes(new, field["id"]) for new in self.unsettled)):
            return None
        s, store = row(self.symbols, root["symbol"]), self.c.store
        # No reference to a reference exists, so only this function can
        # point it somewhere else.
        if (s["owner"] != self.f or s["flags"] & (GLOBAL | CAPTURE | BUILTIN | 1 | 16)
                or store.kind(s["type_id"]) != REF_TYPE or store.kind(store.strip(s["type_id"])) != RECORD):
            return None
        return "field", root["symbol"], field["id"]

    def variable(self, n):
        """The number that a node names, or None if no fact can hold it."""
        x = self.owned(n)
        return self.held(n) if x is None else x

    def owned(self, n):
        """The number that a node names, or None if others can change it."""
        if n["kind"] == NAME and self.local(n["symbol"]):
            return n["symbol"]
        if n["kind"] != MEMBER or n["flags"] & RELATIVE or n["type_id"] not in BITS:
            return None
        root = row(self.nodes, n["left"])
        if (root["kind"] != NAME or root["symbol"] < 0 or root["coerced_type"] != -1 or n["symbol"] < 0
                or self.c.store.kind(self.type(root["symbol"])) != RECORD or not self.own(root["symbol"])
                or any(place.root == root["symbol"] for place, _ in self.building)):
            return None
        field = row(self.nodes, n["symbol"])
        return ("field", root["symbol"], field["id"]) if (field["kind"], field["type_id"]) == (6, n["type_id"]) else None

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
        return self.named(place.root, place.fields[0] if place.fields else -1)

    def named(self, root, field=-1):
        key = "len", root, field
        if key not in self.arrays:
            try:
                cells = self.c.descriptor(self.f, *key[1:], early=False)[0]
            except ValueError:
                cells = None
            self.arrays[key] = cells
        own = not row(self.symbols, root)["flags"] & GLOBAL

        def apart(cell, place, written):
            # A result only shares a variable of this function that is also
            # returned. RETURN sees to the values that follow it.
            return (own and place.root is None and not place.fields and cell[0].direct or
                    written is not None and self.c.apart(self.f, cell, place, written))
        known = self.arrays[key] and all(apart(cell, *new) for new in self.building for cell in self.arrays[key])
        return key if known else None

    def count(self, i):
        """The number of elements that the type of an array fixes."""
        store = self.c.store
        t = store.strip(row(self.nodes, i)["type_id"])
        t = row(store.types, t)
        return t["count"] if t["kind"] == ARRAY_TYPE and t["array_kind"] == 0 else 0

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
        if n["kind"] == CAST:
            return k == 0 and n["type_id"] == 5 and (
                self.most(n["id"], facts) is not None or bool(self.masked(n["left"], facts)))
        if n["kind"] == INTEGER:
            return n["integer"] >= k
        a = self.length(n["id"])
        if a:
            return size(a, facts) >= k
        if k == 0 and n["type_id"] in UNSIGNED:
            return True
        x = self.variable(n)
        if x is not None:
            return ("least", x, k) in facts or k == 0 and ("least", x, 1) in facts
        if n["kind"] != BINARY or n["symbol"] != -1:
            return False
        a, b = n["left"], n["right"]
        if n["integer"] == AND and k == 0:
            return n["type_id"] in (4, 5) and self.pure(a) and self.pure(b) and any(
                self.least(x, 0, facts) and row(self.nodes, x)["type_id"] == n["type_id"] for x in (a, b))
        if n["integer"] == MINUS and k == 0:
            taken, whole = self.literal(b), self.length(self.value(a)["id"])
            return taken == 1 and self.least(a, 1, facts) or bool(
                whole and taken is not None and 0 <= taken <= size(whole, facts))
        if n["integer"] in (RIGHT, REMAINDER) and k == 0:
            return n["type_id"] in (4, 5) and self.pure(b) and self.least(a, 0, facts)
        if n["integer"] in (PLUS, TIMES) and k == 0 and self.most(n["id"], facts) is not None:
            return True
        return (n["integer"] == PLUS and self.literal(b) == 1 and self.least(a, 0, facts)
                and self.room(n["type_id"], self.above(a, facts)))

    def most(self, i, facts):
        """A number that an expression never exceeds, or None.

        For unsigned 64 bits, and for sums and products, it also says that
        the value fits in a signed number and is not negative.
        """
        n = self.value(i)
        ty, a, b = n["type_id"], n["left"], n["right"]
        if n["coerced_type"] != -1 or ty not in BITS and ty != U64:
            return None
        if n["kind"] == INTEGER:
            return n["integer"] if ty != U64 or 0 <= n["integer"] < 1 << 63 else None
        if n["kind"] == UNARY and n["integer"] == MINUS and n["symbol"] == -1 and ty == 5:
            k = self.literal(n["left"])
            return -k if k is not None and k >= 0 else None
        if self.length(n["id"]):
            known = most(self.length(n["id"]), facts)
            return LONGEST if known is None else known
        if n["kind"] == CAST:
            wide = row(self.nodes, a)
            return self.most(a, facts) if ty == 5 and wide["type_id"] == U64 and wide["coerced_type"] == -1 else None
        cap = (1 << BITS[ty]) - 1 if ty in UNSIGNED else None
        x = self.variable(n)
        if x is not None:
            known = most(x, facts)
            return min((x for x in (known, cap) if x is not None), default=None)
        if (n["kind"] != BINARY or n["symbol"] != -1 or ty not in (4, 5, U64) and n["integer"] != AND
                or not (self.pure(a) and self.pure(b))):
            return cap
        if n["integer"] == AND:
            sides = [(x, self.most(x, facts)) for x in (a, b) if row(self.nodes, x)["type_id"] == ty]
            return min((m for x, m in sides if m is not None and (ty == U64 or self.least(x, 0, facts))), default=cap)
        if ty == U64 or not self.least(a, 0, facts):
            return None
        k = self.literal(b)
        if n["integer"] == REMAINDER:
            return k - 1 if k is not None and k > 0 else None
        x = self.most(a, facts)
        if x is None:
            return None
        if n["integer"] == RIGHT:
            return x >> k if k is not None and 0 <= k < BITS[ty] else x
        if n["integer"] == MINUS:
            return x - max(k or 0, 0) if self.least(b, 0, facts) else None
        y = self.most(b, facts) if n["integer"] in (PLUS, TIMES) and self.least(b, 0, facts) else None
        if y is None:
            return None
        total = x + y if n["integer"] == PLUS else x * y
        return total if total < 1 << BITS[ty] - 1 else None

    def room(self, ty, limits):
        """Whether adding one to a value of this type cannot wrap."""
        def fits(y):
            if ty == 5:
                return True
            if type(y) is int or y[0] == "field":
                return self.type(y) == ty
            if y[0] != "limit":
                return False
            over = row(self.nodes, row(self.nodes, y[1])["left"])
            return (row(self.nodes, over["right"]) if over["kind"] == RANGE else over)["type_id"] == ty
        return any(strict and fits(y) for y, strict in limits)

    def above(self, i, facts):
        """Limits y with x < y or x <= y, as pairs of y and strictness."""
        n = self.value(i)
        if n["coerced_type"] != -1:
            return set()
        x = self.variable(n)
        if x is not None:
            return {(x, False)} | {f[2:] for f in upper(facts).get(x, ()) if f[0] == "below"}
        a = self.length(n["id"])
        if a:
            return {(a, False)}
        if n["kind"] == CAST and n["type_id"] == 5:
            return self.masked(n["left"], facts)
        if n["kind"] == BINARY and n["symbol"] == -1 and n["type_id"] in (4, 5) and (self.literal(n["right"]) or 0) > 0:
            if n["integer"] == PLUS and self.literal(n["right"]) == 1:
                limits = self.above(n["left"], facts)
                return {(y, False) for y, strict in limits if strict} if self.room(n["type_id"], limits) else set()
            if n["integer"] == MINUS and self.least(n["left"], 0, facts):
                return {(y, True) for y, _ in self.above(n["left"], facts)}
        if n["kind"] == BINARY and n["symbol"] == -1 and n["type_id"] in (4, 5):
            # These never exceed an operand that is not negative.
            a, b = n["left"], n["right"]
            if self.pure(a) and self.pure(b):
                sides = {AND: (a, b), RIGHT: (a,), REMAINDER: (a,)}.get(n["integer"], ())
                return {y for x in sides if row(self.nodes, x)["type_id"] == n["type_id"]
                        and self.least(x, 0, facts) for y in self.above(x, facts)}
        return set()

    def masked(self, i, facts):
        """Limits of an unsigned 64-bit number that fits in a signed one."""
        n = row(self.nodes, i)
        if n["type_id"] != U64 or n["coerced_type"] != -1 or not self.pure(i):
            return set()
        if n["kind"] == CAST:
            a = row(self.nodes, n["left"])
            signed = a["type_id"] == 5 and a["coerced_type"] == -1 and self.least(a["id"], 0, facts)
            return self.above(a["id"], facts) if signed else set()
        if n["kind"] == BINARY and n["symbol"] == -1 and n["integer"] == AND:
            # It never exceeds either side.
            return self.masked(n["left"], facts) | self.masked(n["right"], facts)
        return set()

    def inside(self, i, facts):
        n = row(self.nodes, i)
        if n["flags"] & RELATIVE or not self.least(n["right"], 0, facts):
            return False
        goal, k = self.array(n["left"]), self.most(n["right"], facts)
        if goal is not None and not self.pure(n["right"]):
            return False  # computing the index can change the array
        if k is not None and k < (self.count(n["left"]) if goal is None else size(goal, facts)):
            return True
        return goal is not None and self.reaches(n["right"], goal, True, facts)

    def reaches(self, i, goal, below, facts):
        """Whether an expression is less than a limit, or at most the limit."""
        pending, seen = list(self.above(i, facts)), set()
        while pending:
            y, strict = pending.pop()
            if (y, strict) in seen:
                continue
            seen.add((y, strict))
            if y == goal and (strict or not below):
                return True
            pending.extend((f[2], strict or f[3]) for f in upper(facts).get(y, ()) if f[0] == "below")
        return False

    def part(self, i, facts):
        """Whether 0 <= start <= end <= length holds for a slice."""
        n = row(self.nodes, i)
        start, end = n["right"], n["third"]
        if n["flags"] & RELATIVE or any(
                x >= 0 and not (self.pure(x) and self.least(x, 0, facts)) for x in (start, end)):
            return False
        goal = self.array(n["left"])
        last = self.count(n["left"]) if goal is None else size(goal, facts)

        def fits(x):
            k = self.most(x, facts)
            return k is not None and k <= last or goal is not None and self.reaches(x, goal, False, facts)
        if start < 0 or end < 0:
            return all(fits(x) for x in (start, end) if x >= 0)
        k, e = self.most(start, facts), self.value(end)
        low = self.literal(end) if e["kind"] == INTEGER else int(self.least(end, 1, facts))
        y = self.length(e["id"]) or self.variable(e)
        return fits(end) and (k is not None and low is not None and k <= low
                              or y is not None and self.reaches(start, y, False, facts))

    def checked(self, n, facts):
        """Facts after an index that would have trapped if out of bounds."""
        a, x, k = self.array(n["left"]), self.value(n["right"]), self.literal(n["right"])
        if k is not None and k >= 0 and a and not n["flags"] & RELATIVE:
            return sized(a, k + 1, facts)
        s = self.variable(x)
        if n["flags"] & RELATIVE or x["coerced_type"] != -1 or s is None:
            return facts
        facts |= {("least", s, 0)} | ({("below", s, a, True)} if a else set())
        return facts if a or not self.count(n["left"]) else capped(s, self.count(n["left"]) - 1, facts)

    # How evaluation changes the facts.

    def forget(self, s, facts):
        """Drop what mentions a variable that now holds another value."""
        gone = lambda x: x == s or type(x) is tuple and x[0] != "limit" and x[1] == s
        return frozenset(f for f in facts if not any(gone(x) for x in f[1:3 if f[0] in ("below", "same") else 2]))

    def replaced(self, place, facts):
        """Drop the numbers in a local record that is stored to."""
        if not place.direct or place.root is None:
            return facts
        gone = {("field", place.root, f) for f in place.fields[:1]}
        return frozenset(f for f in facts if not any(
            x in gone or not gone and type(x) is tuple and x[:2] == ("field", place.root)
            for x in f[1:3]))

    def touch(self, touched, facts):
        """Drop the numbers behind references that a write can change."""
        def gone(x):
            return (type(x) is tuple and x[0] == "field" and self.c.store.kind(self.type_of(x[1])) == REF_TYPE
                    and self.fields.changes(touched, x[2]))
        if facts is None or not touched:
            return facts
        return frozenset(f for f in facts if not any(map(gone, f[1:3])))

    def write(self, facts, place, lost, grown=frozenset()):
        def stays(key, kinds):
            return all(self.c.apart(self.f, cell, place, kinds) for cell in self.arrays[key])
        return self.keep(facts, lambda key: stays(key, lost), lambda key: stays(key, lost | grown))

    def called(self, facts, effect):
        def stays(key, *changed):
            if key[2] < 0 and not row(self.symbols, key[1])["flags"] & GLOBAL and self.c.private(self.f, key[1]):
                return True
            return effect is not None and not {kind for _, kind in self.arrays[key]} & set().union(*changed)
        lost, grown, touched = effect or ((), (), frozenset({Fields.ANY}))
        facts = self.touch(touched, facts)
        return self.keep(facts, lambda key: stays(key, lost), lambda key: stays(key, lost, grown))

    @staticmethod
    def keep(facts, shrinks, grows):
        """Facts whose lengths did not shrink, or did not change at all."""
        out = set()
        for f in facts:
            names, fixed = lengths(f)
            if all(map(shrinks, names)) and all(map(grows, fixed)):
                out.add(f)
        return frozenset(out)

    def store(self, s, i, facts):
        """Facts after a variable takes the value of an expression."""
        n = row(self.nodes, i)
        new = set()
        if type(s) is int and not self.local(s):
            return self.view(s, i, facts)
        if n["coerced_type"] == -1 and widens(n["type_id"], self.type(s)):
            new = {("least", s, k) for k in (0, 1) if self.least(i, k, facts)}
            new |= {("below", s, *limit) for limit in reached(self.above(i, facts), facts)
                    if limit[0] != s and not (type(limit[0]) is tuple and limit[0][1] == s)}
            return capped(s, self.most(i, facts), self.forget(s, facts) | new)
        return self.forget(s, facts)

    def view(self, s, i, facts):
        """Facts after a slice variable takes the value of an expression."""
        facts = self.forget(s, facts)
        n, store = row(self.nodes, i), self.c.store
        while n["kind"] == PART and n["right"] == n["third"] == -1 and not n["flags"] & RELATIVE:
            i, n = n["left"], row(self.nodes, n["left"])
        t = row(self.symbols, s)["type_id"]
        if store.kind(t) != SLICE_TYPE and not store.owner(t):
            return facts
        a = self.named(s)
        if a is None:
            return facts
        if n["kind"] == LIST and n["type_id"] == t and n["coerced_type"] == -1:
            return sized(a, len(list(chain(self.nodes, n["first"]))), facts)
        if store.kind(t) != SLICE_TYPE:
            return facts
        if n["kind"] == TEXT and n["coerced_type"] == -1:
            try:
                return sized(a, len(output_bytes(self.c.text(n["token"]))), facts)
            except ValueError:
                return facts  # another kind of text
        if n["kind"] in (NAME, MEMBER, UNARY):
            seen = n["coerced_type"] if n["coerced_type"] >= 0 else n["type_id"]
            b = self.array(i) if store.kind(store.strip(seen)) in (SLICE_TYPE, ARRAY_TYPE) else None
            if b:
                facts = sized(a, size(b, facts), facts | {("below", a, b, False), ("below", b, a, False)})
        elif n["kind"] == CALL and builtin(self.c, n) == "read" and n["coerced_type"] == -1:
            if self.c.text(row(self.symbols, n["symbol"])["name_token"]) == "bytes_of":
                t = row(store.types, store.strip(row(self.nodes, n["first"])["type_id"]))
                element = row(store.types, t["element"]) if t["element"] >= 0 else None
                if t["kind"] == ARRAY_TYPE and t["array_kind"] == 0 and element["kind"] in (3, 4):
                    facts = sized(a, t["count"] * element["count"] // 8, facts)
        return facts

    def compare(self, op, a, b, facts):
        """Facts that hold where a comparison of two values is true."""
        if op in (GT, GE):
            op, a, b = {GT: LT, GE: LE}[op], b, a
        new = set()
        x, y = self.value(a), self.value(b)
        sizes, caps = {}, {}
        for n, other in (x, b), (y, a):
            s = self.length(n["id"])
            if s:
                # The other side is a number that this length reaches.
                m = self.value(other)
                low = self.literal(other) if m["kind"] == INTEGER else int(self.least(other, 1, facts))
                if low is not None and (op == EQ or n is y and op in (LT, LE)):
                    sizes[s] = low + (op == LT and (m["kind"] == INTEGER or self.least(other, 0, facts)))
                elif op == NE and self.literal(other) == size(s, facts):
                    sizes[s] = size(s, facts) + 1
            else:
                s = self.variable(n)
            if s is None:
                continue
            if n is x and op in (LT, LE) or op == EQ:
                new |= {("below", s, limit, strict or op == LT) for limit, strict in self.above(other, facts)
                        if limit != s}
                if not self.length(n["id"]) and (k := self.most(other, facts)) is not None:
                    caps[s] = k - (op == LT)
            if self.length(n["id"]):
                continue
            if n is y and op in (LT, LE) or op == EQ:
                if self.least(other, 0, facts):
                    new.add(("least", s, 0))
                if self.least(other, 0 if op == LT else 1, facts):
                    new.add(("least", s, 1))
            k = self.literal(other)
            if k is not None and k > 0 and (n is y and op in (LT, LE) or op == EQ):
                # An array that this number fits in is as long.
                for f in upper(facts).get(s, ()):
                    if f[0] == "below" and type(f[2]) is tuple and f[2][0] == "len":
                        sizes[f[2]] = max(sizes.get(f[2], 0), k + (op == LT) + f[3])
            if op == NE and self.literal(other) == 0 and self.least(n["id"], 0, facts):
                new.add(("least", s, 1))
        facts |= new
        for a, k in sizes.items():
            facts = sized(a, k, facts)
        for s, k in caps.items():
            facts = capped(s, k, facts)
        return facts

    def pure(self, i):
        n = row(self.nodes, i)
        if n["kind"] in (INTEGER, NAME) or self.variable(n) is not None:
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
            if (facts is not None and op in NEGATED and n["aux"] in BITS and self.pure(a) and self.pure(b)
                    and all(x["coerced_type"] == -1 and widens(x["type_id"], n["aux"]) for x in sides)):
                return self.compare(op, a, b, facts), self.compare(NEGATED[op], a, b, facts)
            return facts, facts
        facts = self.visit(i, facts)
        return facts, facts

    def repeat(self, node, facts, turn):
        """Weaken the entry facts until one more turn keeps them."""
        for turns in count():
            back, done = turn(facts)
            weaker = join([facts, back, *self.continues.get(node, [])])
            if turns > 1:
                # An upper limit that turns keep raising could rise for ever.
                weaker -= {f for f in weaker if f[0] == "most" and f not in facts}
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
                facts = capped(limit, self.most(over["right"], facts), facts)
                turn = {("below", s, limit, True)}
                if self.least(over["left"], 0, facts):
                    turn.add(("least", s, 0))
        elif over["type_id"] in BITS:
            # Counts from zero up to a number that is read once.
            s = bindings[0]["symbol"]
            if (len(bindings) == 1 and self.local(s) and self.pure(over["id"]) and over["coerced_type"] == -1
                    and row(self.symbols, s)["type_id"] == over["type_id"]):
                entry = {("below", limit, *y) for y in self.above(over["id"], facts)}
                facts = capped(limit, self.most(over["id"], facts), facts)
                turn = {("below", s, limit, True), ("least", s, 0)}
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
        if k == FILL and n["flags"] & DEFAULT:
            # A default with effects runs again for every element.
            def once(start):
                facts = start
                for child in self.c.children(n):
                    facts = self.visit(child["id"], facts)
                return facts, start
            return self.repeat(i, facts, once)
        if k not in PLAIN and k not in (UNARY, BINARY, CALL, VARIABLE, BINDING, RETURN, BREAK, CONTINUE):
            # The parts of any other node, such as the arms of a match,
            # may run in any order or not at all.
            for child in self.c.children(n):
                self.visit(child["id"], frozenset())
            return frozenset()
        if k == CALL and builtin(self.c, n) == "read" and n["type_id"] in (-1, 0):
            if self.c.text(row(self.symbols, n["symbol"])["name_token"]) == "assert":
                return self.condition(n["first"], facts)[0]
        if k in (RETURN, BREAK) and not stays(self.c, self.f, self.inner, n):
            # The values can be built in place, over anything that this
            # function also reaches. Nothing is known while that goes on.
            self.building.append((Place(None), None))
            self.unsettled.append(frozenset({Fields.ANY}))
            for child in self.c.children(n):
                self.visit(child["id"], frozenset())
            self.building.pop()
            self.unsettled.pop()
            if k == BREAK:
                if n["symbol"] < 0:
                    raise Unsupported
                self.breaks.setdefault(n["symbol"], []).append(frozenset())
            return None
        stored = False
        for child in self.c.children(n):
            # Storing one result can overwrite a local that another return
            # gives back, before the next result is computed.
            facts = self.visit(child["id"], frozenset() if stored and facts is not None else facts)
            stored |= k in (RETURN, BREAK) and self.c.store.kind(child["type_id"]) not in NUMBERS
        if facts is None or k in PLAIN and k not in (INDEX, PART):
            return facts
        if k == PART:
            self.ok[i] = self.part(i, facts)
            return facts
        if k == INDEX:
            self.ok[i] = self.inside(i, facts)
            return self.checked(n, facts) if self.ok[i] or not n["flags"] & PROVEN else facts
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
                facts = self.write(facts, effect[0], effect[1], effect[2])
                facts = self.touch(changed(self.fields, self.c, n), facts)
                a = self.array(n["first"])
                if a and self.c.text(row(self.symbols, n["symbol"])["name_token"]) == "push":
                    facts = sized(a, size(a, facts) + 1, facts)
                return facts
        return frozenset()

    def step(self, target, op, k, facts):
        """Add or take a constant in place."""
        n = row(self.nodes, target)
        s = self.owned(n)
        facts = self.touch(self.fields.write(target), facts)
        if s is None:
            return facts
        new = set()
        if k == 1:
            limits = {f[2:] for f in upper(facts).get(s, ()) if f[0] == "below"}
            low = self.least(target, 0, facts)
            ty = self.type(s)
            old = most(s, facts)
            fits = old is not None and old + 1 < 1 << BITS[ty] - 1
            if op == PLUS and (fits or self.room(ty, limits)):
                new = {("least", s, 0), ("least", s, 1)} if low else set()
                new |= {("below", s, y, False) for y, strict in limits if strict}
                return capped(s, old + 1 if fits else None, self.forget(s, facts) | new)
            if op == MINUS and low and (ty not in UNSIGNED or ("least", s, 1) in facts):
                new = {("below", s, y, True) for y, _ in limits}
                if ("least", s, 1) in facts:
                    new.add(("least", s, 0))
                return capped(s, old, self.forget(s, facts) | new)
        return self.forget(s, facts) | new

    def assign(self, n, facts):
        c, store = self.c, self.c.store
        left = row(self.nodes, n["left"])
        if left["kind"] not in (NAME, MEMBER, INDEX) or n["symbol"] != -1:
            # Several results can go to places that the right side reads.
            facts = self.visit(n["left"], facts)
            self.building.append((Place(None), None))
            self.unsettled.append(frozenset({Fields.ANY}))
            self.visit(n["right"], frozenset())
            self.building.pop()
            self.unsettled.pop()
            return frozenset()
        facts = self.visit(n["left"], facts)
        rebinds = n["integer"] == REBIND and store.kind(left["type_id"]) == REF_TYPE
        touched = self.fields.write(left["id"], rebinds)
        if facts is not None and n["integer"] in (SET, REBIND):
            # An array or a record is built in place. If the right side jumps out, a
            # part of the new value is already there.
            written = cells(store, left["type_id"])
            place = c.pointee(left["id"])
            if left["type_id"] not in BITS:
                facts = self.replaced(place, facts)
            facts = frozenset() if written is None else self.write(facts, place, written)
            facts = self.touch(touched, facts)
        whole = left["type_id"] not in BITS
        if whole:
            # Each part is stored before the next one runs. Until all are
            # there, nothing learned about the old value counts.
            self.building.append((c.pointee(left["id"]), cells(store, left["type_id"])))
            self.unsettled.append(touched)
        facts = self.visit(n["right"], facts)
        if whole:
            self.building.pop()
            self.unsettled.pop()
        if facts is None:
            return None
        # The store follows the right side, which can shrink the array.
        i = left
        while i["kind"] in (MEMBER, INDEX, PART, UNARY):
            if i["kind"] in (INDEX, PART):
                again = self.inside if i["kind"] == INDEX else self.part
                self.ok[i["id"]] = self.ok[i["id"]] and again(i["id"], facts)
            i = row(self.nodes, i["left"])
        ty = left["type_id"]
        facts = self.touch(touched, facts)
        if rebinds and left["kind"] == NAME:
            facts = self.forget(left["symbol"], facts)
        s = self.owned(left)
        if s is not None:
            if n["integer"] == SET:
                return self.store(s, n["right"], facts)
            k = 1 if n["integer"] in (INCREMENT, DECREMENT) else self.literal(n["right"])
            op = {ADD_TO: PLUS, INCREMENT: PLUS, TAKE_FROM: MINUS, DECREMENT: MINUS}.get(n["integer"])
            return self.step(left["id"], op, k, facts)
        if n["integer"] == REBIND and store.kind(ty) == REF_TYPE:
            place, written = c.place(left["id"]), {store.key(ty)}
        else:
            place, written = c.pointee(left["id"]), cells(store, ty)
        if written is None:
            return frozenset()
        facts = self.replaced(place, facts)
        facts = self.write(facts, place, written)
        return self.view(left["symbol"], n["right"], facts) if left["kind"] == NAME and n["integer"] == SET else facts


def collect(ir):
    """The indices and slices that are in bounds whenever control reaches them."""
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
