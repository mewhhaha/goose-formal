"""Propose proofs for read-only queries with any nesting of loops.

The source tree, the model and the emitted code each repeat a loop with a
limit. Every loop stays closed until a proof opens one round of it. A goal in
which both sides wait for the same loop is an arrival at that loop. Generalising
all arrivals at a loop, until each one fits, gives the statement for an
induction on its rounds: a value that a round changes becomes a variable, and
two values that always change together share one variable. If the loop goes over
the elements of a table, the proof that it ends also keeps the relation between
its index and its remaining rounds (src/Countdown.bend). The statement about
an inner loop also mentions the rounds that the outer loop has left, and takes
the outer induction hypothesis as an argument. Bend and BendTT check every
proposal against the actual interpreters.
"""

import re
import shutil
import sys
import tempfile
from itertools import count, product
from pathlib import Path

import proof_search
from proof_paths import _reduction_lock, replace, terms
from proof_recursion import ALIASES, IMPORTS, RUN, Search, Text, call, substitute, var, variables
from trusted.capture import query_loops
from trusted.loops import write_limits
from proof_terms import Book, Neutral, Term, Unsupported

# The functions that expand a loop, with the rounds that are left as the
# first argument.
EXPANDED = ("Goose_3a_descend", "Wasm_3a_rounds__left")
FUEL = var("n")
UNLESS = "Recursion_3a_unless"


def is_loop(term):
    return term.name in EXPANDED or term.name.startswith("Model_3a_loop")


class LoopBook(Book):
    """Unfold a loop only if its rounds are 0 or 1n+k for a variable k."""

    def invoke(self, fn, args):
        if fn in EXPANDED or fn.startswith("Model_3a_loop"):
            rounds = self.quote(args[0])
            if rounds != Term("#", (0,)) and not (rounds.name == ".Succ" and rounds.args[0].name.startswith("$")):
                return self.wrap_call(fn, args)
        return super().invoke(fn, args)


class Types:
    """The declared types of all constructor fields and function parameters."""

    def __init__(self, sources):
        self.fields, self.params = {}, {}
        for module, text in sources.items():
            text = re.sub(r"#[^\n]*", "", text)
            local = set(re.findall(r"^type (\w+)", text, re.M))
            imports = dict((alias, name) for name, alias in re.findall(r"^import \./(\w+)\.bend as (\w+)", text, re.M))

            def full(ty):
                ty = re.sub(r"\s+", "", ty)
                ty = re.sub(r"(?<![\w.&])([A-Z]\w*)(?![\w.])", lambda m: f"{module}.{m[1]}" if m[1] in local else m[1], ty)
                return re.sub(r"\b(\w+)\.(\w+)", lambda m: f"{ALIASES.get(imports.get(m[1], m[1]), m[1])}.{m[2]}", ty)

            for body in re.findall(r"^type \w+[^\n]*:\n((?:(?:  [^\n]*)?\n)+)", text, re.M):
                for name, args in re.findall(r"(\w+)\{([^{}]*)\}", body):
                    self.fields[f".{module}_3a_{name}".replace("_", "__").replace("__3a__", "_3a_")] = self.split(args, full)
            for name, args in re.findall(r"^def (\w+)\(((?:[^()]|\([^()]*\))*)\)", text, re.M):
                self.params[f"{module}_3a_" + name.replace("_", "__")] = self.split(args, full)

    @staticmethod
    def split(args, full):
        found, depth, start = [], 0, 0
        for i, c in enumerate(args + ","):
            depth += c in "<({"
            depth -= c in ")}" or c == ">" and args[i - 1] != "-"
            if c == "," and depth == 0:
                if args[start:i].strip():
                    name, _, ty = args[start:i].partition(":")
                    if "~" not in name:
                        found.append(full(ty) or None)
                start = i + 1
        return found

    def arguments(self, term, ty):
        if term.name in (".Con", ".Some"):
            inner = re.fullmatch(r"(?:List|Maybe)<&2,(.*)>", ty or "")
            item = inner[1] if inner else None
            return [item, ty] if term.name == ".Con" else [item]
        if term.name == ".Succ":
            return ["Nat"]
        if term.name.startswith(RUN):
            return ["W.Code", "W.Flow", "Nat", "Nat", "Nat", "Nat"]
        known = self.fields if term.name.startswith(".") else self.params
        found = known.get(term.name, [])
        return found if len(found) == len(term.args) else [None] * len(term.args)


class Rounds(Text):
    """Print a run with separate budgets for each loop."""

    def plain(self, term):
        if term.name.startswith(RUN):
            code, flow, m, limit, inner, budget = term.args
            if limit != inner or limit != Term("#", (10,)):
                raise Unsupported("a loop inside a run with other limits")
            args = ", ".join(map(self.show, (code, flow, m, budget)))
            return f"W.looped_within({args})"
        return super().plain(term)


def generalise(types, lemma, new, fresh):
    """The most specific sides that cover a statement and a new goal, and the new variables."""
    pairs, kinds = {}, {}

    def opened(a, b, ty):
        if (a, b) not in pairs:
            if ty is None:
                raise Unsupported(f"no type for the part of a round {a.pretty()[:120]} / {b.pretty()[:120]}")
            reuse = a.name[1:] in lemma.open and a.name[1:] not in kinds
            name = a.name[1:] if reuse else f"x{next(fresh)}"
            pairs[a, b] = var(name)
            kinds[name] = ty
        return pairs[a, b]

    done = {}

    def visit(a, b, ty, seen=frozenset()):
        key = a, b, ty, seen
        if key not in done:
            done[key] = cover(a, b, ty, seen)
        return done[key]

    def cover(a, b, ty, seen):
        if a == b:
            return a
        chain = a.name in (".Wasm_3a_SetAt", ".Goose_3a_Bind")
        if (a.name != b.name or len(a.args) != len(b.args) or a.name == "#" or a.name.startswith("$")
                or not a.args or ty == "Nat" or chain and (a.args[0] != b.args[0] or a.args[0] in seen)):
            return opened(a, b, ty)
        if chain:
            # What a newer value hides is never read again.
            slot, value, rest = a.args
            _, other, tail = b.args
            kind = types.arguments(a, ty)
            return Term(a.name, (slot, visit(value, other, kind[1]), visit(rest, tail, kind[2], seen | {slot})))
        return Term(a.name, tuple(visit(x, y, t) for x, y, t in zip(a.args, b.args, types.arguments(a, ty))))

    return tuple(visit(a, b, None) for a, b in zip(lemma.sides, new)), kinds


def match(pattern, term, names, found):
    if pattern.name.startswith("$") and pattern.name[1:] in names:
        return found.setdefault(pattern.name[1:], term) == term
    if pattern.name != term.name or len(pattern.args) != len(term.args):
        return False
    if pattern.name == "#":
        return pattern == term
    return all(match(a, b, names, found) for a, b in zip(pattern.args, term.args))


def start_loops(term, loops):
    """Name the rounds that these loops have left, but not in the body of another loop."""
    done = {}

    def visit(t):
        if t in loops:
            return Term(t.name, (FUEL, *t.args[1:]))
        if not t.args or t.name == "#" or is_loop(t):
            return t
        if t not in done:
            done[t] = Term(t.name, tuple(map(visit, t.args)))
        return done[t]

    return visit(term)


class Counted(Exception):
    """The variable of a loop that holds its index in a table."""


class Roomy(Exception):
    """A variable that some rounds of a loop count down, which can become negative."""


class Widen(Exception):
    """An arrival that the current statement about a loop does not cover."""


class Lemma:
    """The statement about any number of remaining rounds of one loop."""

    def __init__(self, index, name, sides, params, kinds, size=None, counter=None, floor=None, rooms=()):
        self.index = index
        self.name = name
        self.sides = sides
        # The rounds at the start, less one, and the index that counts up to it.
        # With a floor, the index starts at most there and counts down to the floor.
        self.size = size
        self.counter = counter
        self.floor = floor
        # Other variables that lose one in some rounds.
        self.rooms = list(rooms)
        free = set().union(*map(variables, sides)) - {"n"}
        # The facts about an enclosing loop mention its next index.
        free |= {p for p in params if re.fullmatch(r"y\d+", p) and f"r{p[1:]}" in free}
        if size:
            free |= variables(size)
        self.params = {**{p: t for p, t in params.items() if p in free}, **{x: t for x, t in kinds.items() if x in free}}
        self.open = [x for x in self.params if x in kinds]
        # The enclosing loops whose rounds go on behind this one.
        self.outer = [int(p[1:]) for p in self.params if re.fullmatch(r"r\d+", p)]

    def instance(self, sides):
        found = {}
        if not all(match(a, b, self.open, found) for a, b in zip(self.sides, sides)):
            return None
        return tuple(found[p] if p in self.open else var(p) for p in self.params)


def left(lemma, rounds, at):
    """The type of the relation between the rounds and the index of a loop."""
    return call("Falling.Falling" if lemma.floor else "Count.Left", rounds, at, Rounds(lemma.params, "", "").show(lemma.size))


def copied(lemmas):
    """The facts that a proof can use more than once."""
    return {n for i, x in lemmas.items() for n in [f"b{i}"][:bool(x.counter)] + [f"d{i}{y}" for y in x.rooms]}


def outer_facts(lemmas, lemma):
    """What a proof needs to go on with the enclosing loops."""
    found = {}
    for i in lemma.outer:
        if lemmas[i].floor or lemmas[i].rooms:
            raise Unsupported("a loop inside a loop that counts down")
        if lemmas[i].counter:
            found[f"b{i}"] = left(lemmas[i], f"r{i}", f"y{i}")
        found[f"h{i}"] = hypothesis(lemmas, lemmas[i], f"r{i}")
    return found


def own_facts(lemma, rounds):
    found = {f"b{lemma.index}": left(lemma, rounds, lemma.counter)} if lemma.counter else {}
    return {**found, **{f"d{lemma.index}{x}": call("Falling.Room", rounds, x) for x in lemma.rooms}}


def sizes(lemmas):
    """The tables whose lengths must have a clear sign bit, and the ends of loops that count down."""
    return list(dict.fromkeys(t for _, x in sorted(lemmas.items()) if x.counter or x.rooms
                              for t in (x.size, x.floor) if t))


def hypothesis(lemmas, lemma, rounds):
    """The type of the statement about some rounds, for all values that a round changes."""
    values = "".join(f"@+{x}:{lemma.params[x]} -> " for x in lemma.open)
    facts = "".join(f"@{n}:({t}) -> " for n, t in {**own_facts(lemma, rounds), **outer_facts(lemmas, lemma)}.items())
    return f"{values}{facts}{lemma.name}_goal({', '.join([rounds, *lemma.params])})"


def lowers(term, x):
    """Whether a term is one less than a variable."""
    return term == Term("Semantics_3a_difference", (Term("#", (64,)), var(x or ""), Term("#", (1,))))


class Loop(Search):
    """Split tests until both sides start their next round."""

    policy = None

    def __init__(self, plan, params, prefix, kind, lemmas, inside=()):
        super().__init__(plan, params, prefix, kind)
        self.text = Rounds(self.params, prefix, "", plan.book.types)
        self.lemmas = lemmas
        # The loops whose induction hypothesis is available.
        self.around = inside
        self.by_index = {lemma.index: lemma for lemma in lemmas.values()}
        self.used = {}
        # The tables whose length has a clear sign bit, by the name of the fact.
        self.clear = {}
        # The numbers up to a length, and whether the index passed its test.
        self.limits = {}
        self.passed = False

    def sign(self, term):
        """The proof that a number has a clear sign bit, or None."""
        if term.name == "#" and term.args[0] < 2**63:
            return "{==}"
        return self.clear.get(term)

    def last(self, term):
        return self.chain(term)[-1]

    def difference(self, left, right):
        a, b = super().difference(left, right)
        # The tests of the condition come first. The answer mostly asks the
        # same ones, and an excluded input needs no answer.
        if left.name == UNLESS:
            goal, condition = left.args
            a = goal if is_loop(self.last(condition)) or not condition.args else condition
        return a, b

    def step(self, left, right):
        a, b = self.difference(left, right)
        if left.name == UNLESS and left.args[1] == right == Term(".True"):
            return f"excluded({self.text.show(left.args[0])})"
        if left.name == UNLESS and a.name == ".True":
            return self.memo.setdefault((left, right), "{==}")
        ends = [self.last(t) for t in (a, b) if not (t.name.startswith(".") and not t.args)]
        if ends and all(map(is_loop, ends)):
            if left.name == UNLESS and is_loop(self.last(left.args[1])):
                ends.append(self.last(left.args[1]))
            return self.arrive(left, right, ends)
        for side in (a, b):
            test = self.last(side)
            if tests := self.interval(left, right, test):
                return self.bounded(left, right, *tests)
            if self.kind == "Bool" and (found := self.nonnegative(side)):
                return self.length(left, right, *found)
            if self.kind == "Bool" and self.around and self.counts(test):
                return self.counted(left, right, test)
            if self.kind == "Bool" and self.around and self.falls(left, right, test):
                return self.descended(left, right, test)
            if self.kind == "Bool" and self.around and (fact := self.lowered(side)):
                return self.rewrite(left, right, fact[0], Term(".True"),
                                    call("Equal.sym", "Bool", self.text.show(fact[0]), "True{}", fact[1]))
        return super().step(left, right)

    def split(self, left, right, test, kind, cases):
        """Once a value equals a constant, no other test of that value is open."""
        if kind == "Bool" and test.name == "Cmp.is__eq" and test.args[0].name == "Nat.cmp":
            value, constant = test.args[0].args
            if constant.name == "#" and value.name != "#" and any(
                    t.name in ("Nat.cmp", "Signed_3a_compare") and t.args[0] == value and t.args[1] != constant
                    for side in (left, right) for t in terms(side)):
                return self.settled(left, right, test, value, constant)
        return super().split(left, right, test, kind, cases)

    def settled(self, left, right, test, value, constant):
        for side in (left, right):
            self.text.count(side)
        goal = self.goal(*(replace(x, test, var("test")) for x in (left, right)))
        shown, number = self.text.show(value), self.text.show(constant)
        body = "  match test:\n"
        for case in (".True", ".False"):
            sides = [self.simplify(replace(x, test, Term(case))) for x in (left, right)]
            self.path.append(f"{test.pretty()} = {case[1:]};")
            if case == ".True" and sides[0] != sides[1]:
                known = [self.simplify(replace(x, value, constant)) for x in sides]
                motive = self.goal(*(replace(x, value, var("_")) for x in sides))
                proof = f"\n      %Count.equal({shown},{number},sure) : {motive}\n      {self.prove(*known)}"
            else:
                proof = " " + self.prove(*sides)
            self.path.pop()
            body += f"    case {case[1:]}{{}}:{proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), "+test: Bool",
                            f"+sure: {{Nat.is_eq({shown},{number}) == test : Bool}}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(test), "{==}")

    def nonnegative(self, side):
        """A test of the condition that a number has a clear sign bit or is at most a length."""
        test, order = [None, *self.chain(side)][-2:]
        if not test or order.name != "Signed_3a_compare":
            return None
        value, end = order.args
        length = value.name in ("Semantics_3a_rows", "Semantics_3a_count")
        if test.name == "Cmp.is__ge" and end == Term("#", (0,)) and (length or not self.around):
            return test, value
        if test.name == "Cmp.is__le" and end in self.clear and not self.around:
            return test, order.args
        return None

    def length(self, left, right, test, size):
        """Remember that the number passed the test."""
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(*(replace(x, test, var("test")) for x in (left, right)))
        shown = self.text.show(test)
        known, kind = (self.limits, "limit") if isinstance(size, tuple) else (self.clear, "clear")
        fact = f"{kind}{len(known)}"
        use = "sure" if known is self.limits else f"Count.sign({self.text.show(size)},sure)"
        body = "  match test:\n"
        for value in (".True", ".False"):
            if value == ".True":
                known[size] = fact
            self.path.append(f"{test.pretty()} = {value[1:]};")
            proof = self.prove(*(self.simplify(replace(x, test, Term(value))) for x in (left, right)))
            self.path.pop()
            known.pop(size, None)
            proof = re.sub(rf"\b{fact}\b", use, proof)
            body += f"    case {value[1:]}{{}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), "+test: Bool", f"+sure: {{{shown} == test : Bool}}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), shown, "{==}")

    def counts(self, test):
        """Whether a test compares the index of this loop with the end of its table."""
        lemma = self.by_index[self.around[0]]
        if lemma.floor or test.name not in ("Nat.cmp", "Signed_3a_compare") or test.args[1] != lemma.size or test.args[0].name[1:] not in lemma.open:
            return False
        if lemma.counter is None:
            raise Counted(lemma, test.args[0].name[1:], None)
        return test.args[0] == var(lemma.counter)

    def counted(self, left, right, test):
        """Before the end of the table, the next index is exact and has one round less."""
        at, size = test.args
        index = self.around[0]
        if self.sign(size) is None:
            raise Unsupported(f"the condition must include a nonnegative length: {size.pretty()}")
        if test.name != "Nat.cmp":
            order = Term("Nat.cmp", test.args)
            shown = ",".join(map(self.text.show, test.args))
            fact = f"Falling.counted(r{index},{shown},{self.sign(size)},b{index})"
            return self.rewrite(left, right, test, order,
                                call("Equal.sym", "Cmp", self.text.show(test), self.text.show(order), fact))
        one = Term("#", (1,))
        exact = Term("Semantics_3a_safe", (Term(".Semantics_3a_Plus"), Term("#", (63,)), at, one))
        step = Term("Semantics_3a_sum", (Term("#", (64,)), at, one))
        following = f"y{index}"
        self.params[following] = "Nat"
        self.text.count(left)
        self.text.count(right)

        def put(*values):
            sides = left, right
            for term, value in zip((test, exact, step), values):
                sides = tuple(replace(x, term, value) for x in sides)
            return sides

        goal = self.goal(*put(var("inside"), var("exact"), var(following)))
        body = "  match inside exact:\n"
        for inside, sure in ((".LT", ".True"), (".LT", ".False"), (".EQ", None), (".GT", None)):
            sides = put(Term(inside), Term(sure) if sure else var("exact"), var(following))
            if sure == ".False":
                proof = f"Empty.absurd({self.goal(*sides)},b{index})"
            else:
                self.path.append(f"{test.pretty()} = {inside[1:]};")
                proof = self.prove(*map(self.simplify, sides))
                self.path.pop()
            body += f"    case {inside[1:]}{{}} {sure[1:] + '{}' if sure else '_'}: {proof}\n"
        values, facts = self.scope((left, right), body)
        values = [v for v in values if v != following]
        facts = [(n, t) for n, t in facts if n != f"b{index}"]
        show = self.text.show
        turn = f"Count.Turn(inside,exact,{following},r{index},{show(size)})"
        name = self.helper([*self.binders(values, facts), "+inside: Cmp", "+exact: Bool", f"+{following}: Nat",
                            f"+b{index}: {turn}"], goal, body)
        proof = f"Count.next(r{index},{show(at)},{show(size)},{self.sign(size)},b{index})"
        return call(name, *values, *(n for n, _ in facts), *map(show, (test, exact, step)), proof)

    def falls(self, left, right, test):
        """Whether a test compares an index that counts down with the end of its loop."""
        lemma = self.by_index[self.around[0]]
        if test.name != "Signed_3a_compare" or test.args[0].name[1:] not in lemma.open or not lemma.size:
            return False
        if lemma.counter is None:
            if variables(test.args[1]) & set(lemma.open) or not any(
                    lowers(t, test.args[0].name[1:]) for side in (left, right) for t in terms(side)):
                return False
            raise Counted(lemma, test.args[0].name[1:], test.args[1])
        return test.args == (var(lemma.counter), lemma.floor)

    def descended(self, left, right, test):
        """Above the end of the loop, the index is not zero and has a round for each step."""
        at, floor = test.args
        index, size = self.around[0], self.by_index[self.around[0]].size
        if self.sign(size) is None or self.sign(floor) is None:
            raise Unsupported(f"the condition must include nonnegative bounds: {size.pretty()} and {floor.pretty()}")
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(*(replace(x, test, var("inside")) for x in (left, right)))
        body = "  match inside:\n"
        for inside in (".LT", ".EQ", ".GT"):
            self.passed = inside == ".GT"
            self.path.append(f"{test.pretty()} = {inside[1:]};")
            proof = self.prove(*(self.simplify(replace(x, test, Term(inside))) for x in (left, right)))
            self.path.pop()
            self.passed = False
            body += f"    case {inside[1:]}{{}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        facts = [(n, t) for n, t in facts if n != f"b{index}"]
        show = self.text.show
        turn = f"Falling.Turn(inside,r{index},{show(at)},{show(size)})"
        name = self.helper([*self.binders(values, facts), "+inside: Cmp", f"+b{index}: {turn}"], goal, body)
        proof = (f"Falling.turn(r{index},{show(at)},{show(floor)},{show(size)},{self.sign(size)},{self.sign(floor)},"
                 f"b{index})")
        return call(name, *values, *(n for n, _ in facts), show(test), proof)

    def lowered(self, side):
        """A test that always holds when a loop takes one from a variable, and the proof."""
        lemma = self.by_index[self.around[0]]
        i, show = lemma.index, self.text.show
        for test in reversed(self.chain(side)):
            if test.name == "Semantics_3a_safe":
                op, width, value, one = test.args
                if (op, width, one) != (Term(".Semantics_3a_Minus"), Term("#", (63,)), Term("#", (1,))):
                    return None
                x = value.name[1:]
                if x not in lemma.open or not lemma.size:
                    return None
                if x == lemma.counter:
                    if not self.passed:
                        return None
                    return test, f"Falling.live(r{i},{x},{show(lemma.size)},{self.sign(lemma.size)},b{i})"
                if x not in lemma.rooms:
                    raise Roomy(lemma, x)
                return test, f"Falling.safe(r{i},{x},d{i}{x})"
            if (test.name == "Cmp.is__lt" and test.args[0].name == "Nat.cmp" and self.passed
                    and test.args[0].args[1] == lemma.size and lowers(test.args[0].args[0], lemma.counter)):
                return test, f"Falling.inside(r{i},{lemma.counter},{show(lemma.size)},b{i})"
        return None

    def interval(self, left, right, test):
        """A signed range check on the index of a read, and the check of the read."""
        zero = Term("#", (0,))
        if test.name != "Signed_3a_compare":
            return None
        index = test.args[0]
        seen = dict.fromkeys(t for side in (left, right) for t in terms(side))
        low = Term(test.name, (index, zero))
        for high in seen:
            if high.name == test.name and high.args[0] == index and high.args[1] != zero and test in (low, high):
                inside = Term("Cmp.is__lt", (Term("Nat.cmp", high.args),))
                if low in seen and inside in seen:
                    return inside, low, high
        return None

    def bounded(self, left, right, *tests):
        """A read in the signed range succeeds, so only 16 of the 18 cases are left."""
        self.text.count(left)
        self.text.count(right)
        names = "inside", "lo", "hi"

        def put(values):
            sides = left, right
            for test, value in zip(tests, values):
                sides = tuple(replace(x, test, value) for x in sides)
            return sides

        goal = self.goal(*put(map(var, names)))
        body = "  match inside lo hi:\n"
        shown = ("inside the rows", "lower bound", "upper bound")
        for case in product((".True", ".False"), *([(".LT", ".EQ", ".GT")] * 2)):
            sides = put(map(Term, case))
            pattern = " ".join(c[1:] + "{}" for c in case)
            if case[0] == ".False" and case[1] != ".LT" and case[2] == ".LT":
                proof = f"Empty.absurd({self.goal(*sides)},valid)"
            else:
                self.path.append(f"{tests[2].pretty()}: {pattern};")
                proof = self.prove(*map(self.simplify, sides))
                self.path.pop()
            body += f"    case {pattern}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), "+inside: Bool", "+lo: Cmp", "+hi: Cmp",
                            "valid: H.Covered(inside,lo,hi)"], goal, body)
        index, size = tests[2].args
        show = self.text.show
        return call(name, *values, *(n for n, _ in facts), *map(show, tests), f"H.covered({show(index)},{show(size)})")

    def arrive(self, left, right, loops):
        """Use the statement about the loop that both sides run next."""
        for side in (left, right):
            for t in terms(side):
                # An arm can leave an empty block behind the next round. All
                # arrivals must have the same form.
                if t.name.startswith(RUN) and t.args[0] == Term(".Wasm_3a_End") and self.last(t) in loops:
                    fact = f"Frames.ended({', '.join(map(self.text.show, (t.args[1], t.args[2], t.args[5])))})"
                    return self.rewrite(left, right, t, t.args[1], fact)
        rounds = loops[0].args[0]
        loops = [t for t in loops if t.args[0] == rounds]
        key = tuple(t.name if t.name.startswith("Model") else Term(t.name, t.args[1:]) for t in loops)
        sides = tuple(start_loops(t, set(loops)) for t in (left, right))
        lemma = self.lemmas.get(key)
        args = lemma and lemma.instance(sides)
        if args is None:
            raise Widen(key, sides, self.params, rounds.args[0] if rounds.name == ".Succ" else None)
        self.used[key] = lemma
        given = dict(zip(lemma.params, args))
        for a in args:
            self.text.count(a)
        again = rounds == var(f"r{lemma.index}") and lemma.index in self.around
        facts = [*self.relation(lemma, rounds, given, again), *outer_facts(self.by_index, lemma)]
        if again:
            shown = [*(self.text.show(given[x]) for x in lemma.open), *facts]
            return call(f"h{lemma.index}", *shown) if shown else f"h{lemma.index}"
        clear = [self.sign(size) for size in sizes(self.by_index)]
        if None in clear:
            raise Unsupported("the condition must include a nonnegative length for each table that a loop goes over")
        return call(lemma.name, self.text.show(rounds), *map(self.text.show, args), *clear, *facts)

    def relation(self, lemma, rounds, given, again):
        """The fact that the remaining rounds reach the end of the table."""
        i, show = lemma.index, self.text.show
        start = rounds == Term(".Succ", (lemma.size,)) if lemma.size else False
        found = []
        if lemma.counter:
            at = given[lemma.counter]
            if again and lemma.floor and self.passed and lowers(at, lemma.counter):
                found.append(f"Falling.again(r{i},{lemma.counter},{show(lemma.size)},b{i})")
            elif again and not lemma.floor and at == var(f"y{i}"):
                found.append(f"b{i}")
            elif start and lemma.floor and (at, lemma.size) in self.limits and self.sign(at):
                found.append(call("Falling.start", show(lemma.size), show(at), self.sign(lemma.size), self.sign(at),
                                  self.limits[at, lemma.size]))
            elif start and not lemma.floor and at == Term("#", (0,)):
                found.append(f"Count.start({show(lemma.size)})")
            else:
                raise Unsupported(f"no relation between the index and the rounds of a loop: {at.pretty()[:200]}")
        for x in lemma.rooms:
            at = given[x]
            if again and at == var(x):
                found.append(f"Falling.keep(r{i},{x},d{i}{x})")
            elif again and lowers(at, x):
                found.append(f"Falling.step(r{i},{x},d{i}{x})")
            elif start and self.sign(at):
                found.append(call("Falling.begin", show(lemma.size), show(at), self.sign(lemma.size), self.sign(at)))
            else:
                raise Unsupported(f"a loop counts down a number that can start below zero: {at.pretty()[:200]}")
        return found

    def scope(self, data, body):
        free = set().union(*map(variables, data))
        show = self.text.show
        facts = {f"+{n}": f"{{Z.high(63n,{show(size)}) == False{{}} : Bool}}" for size, n in self.clear.items()}
        for (value, size), n in self.limits.items():
            facts[f"+{n}"] = f"{{Cmp.is_le(Z.compare({show(value)},{show(size)})) == True{{}} : Bool}}"
        for i in self.around:
            lemma = self.by_index[i]
            if lemma.floor or lemma.rooms:
                facts.update(own_facts(lemma, f"1n+r{i}"))
                if self.passed:
                    facts[f"b{i}"] = f"Falling.Above(r{i},{lemma.counter},{show(lemma.size)})"
            if lemma.counter and not lemma.floor:
                # Up to the test of the index, the round has not used one up.
                own = i == self.around[0] and f"y{i}" not in free
                facts[f"b{i}"] = left(lemma, *((f"1n+r{i}", lemma.counter) if own else (f"r{i}", f"y{i}")))
            facts[f"h{i}"] = hypothesis(self.by_index, lemma, f"r{i}")
        for test, (name, case, kind) in self.seen.items():
            facts[f"+{name}"] = f"{{{case}{{}} == {show(test)} : {kind}}}"
        facts = [(n, t) for n, t in facts.items() if re.search(rf"\b{n.strip('+')}\b", body)]
        # The types of the hypotheses can mention more than the goal does.
        free |= set(re.findall(r"\w+", " ".join(t for _, t in facts)))
        return [p for p in self.params if p in self.base or p in free], [(n.strip("+"), t) for n, t in facts]

    def binders(self, values, facts):
        many = {*self.clear.values(), *self.limits.values(), *copied(self.by_index), *(n for n, _, _ in self.seen.values())}
        return ([f"+{v}: {self.params[v]}" for v in values]
                + [f"{'+' if n in many else ''}{n}: {t}" for n, t in facts])


class Plan:
    def __init__(self, book, types):
        self.book = book
        self.types = types
        # Every term is written out.
        self.shown = {}
        book.fuel, book.nodes = 30_000_000, 60_000_000

    def normal(self, term):
        return self.book.quote(self.book.unquote(term))


def induct(plan, name, params, left, right, kind):
    """Prove one equality between two programs that run the same loops."""
    left, right = map(plan.normal, (left, right))
    lemmas, texts, fresh, numbers = {}, {}, count(), count()
    for _ in range(200):
        try:
            search = Loop(plan, params, name + "_start", kind, lemmas)
            proof = search.prove(left, right)
            order, waiting = [], list(search.used)

            def visit(key):
                if key in order:
                    return
                text, used, _ = texts.get(key, (None, {}, None))
                if text is None or any(lemmas.get(k) is not v for k, v in used.items()):
                    text, used, _ = texts[key] = turn(plan, lemmas, key, kind)
                for k in used:
                    if k != key and lemmas[k].index not in lemmas[key].outer:
                        visit(k)
                order.append(key)

            for key in waiting:
                visit(key)
            for key in order:
                if texts[key][2]:
                    raise texts[key][2]
            break
        except Widen as widen:
            key, sides, known, size = widen.args
            old = lemmas.get(key)
            if old is None:
                index = next(numbers)
                lemmas[key] = Lemma(index, f"{name}_loop{index}", sides, known, {}, size)
            else:
                merged, kinds = generalise(plan.types, old, sides, fresh)
                kinds = {**{x: old.params[x] for x in old.open if any(x in variables(s) for s in merged)}, **kinds}
                lemmas[key] = Lemma(old.index, old.name, merged, {**old.params, **known}, kinds, old.size,
                                    old.counter if old.counter in kinds else None,
                                    old.floor if old.counter in kinds else None, [x for x in old.rooms if x in kinds])
                forget(lemmas, old.index)
        except Counted as counted:
            lemma, lemma.counter, lemma.floor = counted.args
            texts.clear()
            forget(lemmas, lemma.index)
        except Roomy as roomy:
            lemma, falling = roomy.args
            lemma.rooms.append(falling)
            texts.clear()
            forget(lemmas, lemma.index)
    else:
        raise Unsupported(f"{name}: no statement covers every round")
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    goals = [statement(plan, lemma, kind) for lemma in sorted((lemmas[k] for k in order), key=lambda x: x.index)]
    return "\n\n".join([*goals, *(texts[key][0] for key in order), *search.text.definitions, *search.helpers,
                        f"def {name}({formal}) ->\n  {search.goal(left, right)}:\n  {proof}\n"])


def forget(lemmas, index):
    """Drop the statements about inner loops, which use the old statement about the outer one."""
    for inner in [k for k, v in lemmas.items() if index in v.outer]:
        del lemmas[inner]


def statement(plan, lemma, kind):
    whole = Rounds({"n": "Nat", **lemma.params}, lemma.name + "_side", "", plan.book.types)
    for s in lemma.sides:
        whole.count(s)
    goal = f"{{{whole.show(lemma.sides[0])} == {whole.show(lemma.sides[1])} : {kind}}}"
    formal = ", ".join(f"+{p}: {t}" for p, t in lemma.params.items())
    return "\n\n".join([*whole.definitions, f"def {lemma.name}_goal(+n: Nat, {formal}) -> Data:\n  {goal}"])


def turn(plan, lemmas, key, kind):
    """One round, given the same statement about the rounds that are left."""
    lemma = lemmas[key]
    name, rest = lemma.name, f"r{lemma.index}"
    by_index = {x.index: x for x in lemmas.values()}
    facts = outer_facts(by_index, lemma)
    clear = {size: f"clear{i}" for i, size in enumerate(sizes(by_index))}
    last = Loop(plan, lemma.params, name + "_last", kind, lemmas, tuple(lemma.outer))
    search = Loop(plan, {rest: "Nat", **lemma.params}, name + "_next", kind, lemmas, (lemma.index, *lemma.outer))
    last.clear, search.clear = dict(clear), dict(clear)
    here = ", ".join(lemma.params)
    error = None
    proof = search.prove(*(plan.normal(substitute(s, {"n": Term(".Succ", (var(rest),))})) for s in lemma.sides))
    if lemma.counter:
        never = f"Rec.never(b{lemma.index})" if lemma.floor else f"b{lemma.index}"
        base = f"Empty.absurd({name}_goal(0n, {here}), {never})"
    else:
        try:
            base = last.prove(*(plan.normal(substitute(s, {"n": Term("#", (0,))})) for s in lemma.sides))
        except Unsupported as caught:
            # An inner loop can still show that this one has an index.
            base, error = "", caught
    formal = ", ".join(f"+{p}: {t}" for p, t in lemma.params.items())
    show = Rounds(lemma.params, "", "").show
    fixed = "".join(f", +{n}: {{Z.high(63n,{show(size)}) == False{{}} : Bool}}" for size, n in clear.items())
    given = lambda rounds: "".join(f", {'+' if n in many else ''}{n}: {t}" for n, t in {**own_facts(lemma, rounds), **facts}.items())
    many = copied(by_index)
    moving = [*own_facts(lemma, rest), *facts]
    again = "".join(f"{x} => " for x in [*lemma.open, *moving]) + call(name, rest, here, *clear.values(), *moving)
    text = "\n\n".join([
        *last.text.definitions, *last.helpers, *search.text.definitions, *search.helpers,
        f"def {name}_level(+{rest}: Nat, {formal}{fixed}, h{lemma.index}: {hypothesis(by_index, lemma, rest)}"
        f"{given(f'1n+{rest}')}) ->\n  {name}_goal(1n+{rest}, {here}):\n  {proof}",
        f"def {name}(n: Nat, {formal}{fixed}{given('n')}) -> {name}_goal(n, {here}):\n  match n:\n"
        f"    case 0n: {base}\n"
        f"    case 1n+ +{rest}: {call(name + '_level', rest, here, *clear.values(), again, *moving)}"])
    return text, {**last.used, **search.used}, error


EXTRA = """
def flag(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def present(r: Maybe<&2,Bool>) -> Bool:
  match r:
    case Some{_}: True{}
    case None{}: False{}

def finished(v: S.Value) -> Bool:
  match v:
    case S.Good{_}: True{}
    case _: False{}
"""
HELPERS = """
def excluded(b: Bool) -> Rec.Yes(Rec.unless(b,True{})):
  match b:
    case True{}: {==}
    case False{}: {==}

def allows(+v: S.Value, ok: {v == S.bit(True{}) : S.Value}) -> Rec.Yes(flag(v)):
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : Rec.Yes(flag(_))
  {==}
"""
ANSWERS = """
def given(+r: Maybe<&2,Bool>, +b: Bool, on: Rec.Yes(b), ok: Rec.Yes(Rec.unless(present(r),Bool.not(b)))) ->
  (&a: Bool -> {r == Some{a} : Maybe<&2,Bool>}):
  match r b:
    case Some{+a} _: (a,{==})
    case None{} True{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(ok))
    case None{} False{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(on))

def answered(+r: Maybe<&2,Bool>, ok: Rec.Yes(present(r))) -> (&a: Bool -> {r == Some{a} : Maybe<&2,Bool>}):
  match r:
    case Some{+a}: (a,{==})
    case None{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(ok))
"""
RECORDS = """
def given(+r: S.Value, +b: Bool, on: Rec.Yes(b), ok: Rec.Yes(Rec.unless(finished(r),Bool.not(b)))) ->
  (&a: S.Atom -> {r == S.Good{a} : S.Value}):
  match r b:
    case S.Good{+a} _: (a,{==})
    case S.Fault{} True{}: Empty.absurd((&a: S.Atom -> {S.Fault{} == S.Good{a} : S.Value}),Rec.never(ok))
    case S.Fault{} False{}: Empty.absurd((&a: S.Atom -> {S.Fault{} == S.Good{a} : S.Value}),Rec.never(on))

def answered(+r: S.Value, ok: Rec.Yes(finished(r))) -> (&a: S.Atom -> {r == S.Good{a} : S.Value}):
  match r:
    case S.Good{+a}: (a,{==})
    case S.Fault{}: Empty.absurd((&a: S.Atom -> {S.Fault{} == S.Good{a} : S.Value}),Rec.never(ok))
"""


def inspect(bend, run, source_folder, modules, model):
    """Export the computational terms of the captures and the emitted code."""
    aliases = {**ALIASES, "Contracts": "K"}
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        wanted = [f"{module}.bend" for module in aliases]
        for name in wanted:
            if (source_folder / name).is_file() and not (folder / name).exists():
                shutil.copyfile(source_folder / name, folder / name)
                wanted += re.findall(r"^import\s+\./(\w+\.bend)", (folder / name).read_text(), re.M)
        (folder / "Model.bend").write_text(model)
        for name in ("Capture", "Requires"):
            if f"{name}.bend" in modules:
                (folder / f"{name}.bend").write_text(modules[f"{name}.bend"])
        if "Target.bend" in modules:
            code = re.findall(r"^def (?:(?:code|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|inputs)"
                              r"\(.*\n(?:  .*\n)+", modules["Target.bend"], re.MULTILINE)
            (folder / "Target.bend").write_text(
                "import Base\nimport ./Wasm.bend as W\nimport ./Semantics.bend as S\n\n" + "\n".join(code))
        present = {a: b for a, b in aliases.items() if (folder / f"{a}.bend").exists()}
        (folder / "Inspect.bend").write_text(
            "import Base\n" + "".join(f"import ./{module}.bend as {alias}\n" for module, alias in present.items()) + EXTRA)
        types = Types({path.stem: path.read_text() for path in folder.glob("*.bend")})
        run(bend, "Inspect.bend", "-o", "Inspect.bendtt", cwd=folder)
        return LoopBook((folder / "Inspect.bendtt").read_text()), types


def eligible(capture):
    return "loops" in capture.evidence["functions"][0]


def propose(bend, run, source_folder, modules, model, capture, contracts, expected, supplied_laws=False, target=None):
    """Write PROOF.bend and BACKEND.bend for a query with loops."""
    if contracts and contracts.calls or expected is not None:
        raise Unsupported("a loop with call conditions or an expected result needs a manual proof")
    if not capture.predicate and capture.results:
        raise Unsupported("expected a loop that answers true or false, or changes a record")
    book, types = inspect(bend, run, source_folder, modules, model)
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 20000))
            return proof(book, types, capture, contracts, supplied_laws, target, target_names(modules))
        except RecursionError as error:
            raise Unsupported("the search for a loop proof reached the recursion limit") from error
        except (IndexError, KeyError, StopIteration, Neutral) as error:
            raise Unsupported(f"the search could not reduce the exported program: {error!r}") from error
        finally:
            sys.setrecursionlimit(limit)


def target_names(modules):
    """The parameters of the locals that the emitted code starts with."""
    inputs = re.search(r"^def inputs\((.*)\) -> W\.Locals:", modules.get("Target.bend", ""), re.M)
    return re.findall(r"(\w+): (?:Nat|Bool|List)", inputs[1]) if inputs else []


def machine_limits(capture, target):
    """The limits of the emitted loops, as in the statement of the theorem."""
    def build(name, *args):
        prefix = ".Wasm_3a_" if name.startswith("W.") else "Semantics_3a_"
        return Term(prefix + name[2:], tuple(var("p" + a[5:]) if type(a) is str else a for a in args))

    def number(n, term):
        if term is None:
            return Term("#", (n,))
        for _ in range(n):
            term = Term(".Succ", (term,))
        return term

    root, callees = query_loops(capture.evidence["functions"])
    return write_limits(target, root, callees, call=build, number=number, plus=lambda a, b: Term("Nat.add", (a, b)))


def proof(book, types, capture, contracts, supplied_laws, target, target_inputs=()):
    plan = Plan(book, types)
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = ", ".join(params)
    values = tuple(map(var, params))
    exact = Term(".Semantics_3a_Exact")
    inputs = Term("Capture_3a_inputs", values)
    source = lambda policy: Term("Goose_3a_eval", (Term("Capture_3a_tree"), inputs, policy))
    model = Term("Model_3a_run", values)
    kind, answer = (("Maybe<&2,Bool>", lambda v: Term("Semantics_3a_predicate", (v,))) if capture.predicate else
                    ("S.Value", lambda v: v))
    present = Term("present" if capture.predicate else "finished", (model,))
    condition = contracts.scope["entry"]["requires"] if contracts and contracts.entry else None
    total = present
    if condition:
        allowed = Term("flag", (Term("Goose_3a_eval", (Term("Requires_3a_entry"), inputs, exact)),))
        total = Term(UNLESS, (present, Term("Bool.not", (allowed,))))
    same = induct(plan, "same", params, model, answer(source(exact)), kind)
    answers = induct(plan, "answers", params, total, Term(".True"), "Bool")
    repeat = "".join(f"  +{p} = {p}\n" for p in params)
    law = "Safety.total" if supplied_laws else "L.defined"
    given = names + (", ok" if condition else "")
    alias = "" if supplied_laws else f"def Safety.total({given}):\n  L.defined({given})\n\n"
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    entry = f"G.eval(Requires.entry(),C.inputs({names}),S.Exact{{}})"
    result = (f"given(M.run({names}),flag({entry}),allows({entry},ok),answers({names}))" if condition else
              f"answered(M.run({names}),answers({names}))")
    evaluated = f"G.eval(C.tree(),C.inputs({names}),S.Exact{{}})"
    if capture.predicate:
        evaluated = f"S.predicate({evaluated})"
    script = "\n".join([
        IMPORTS + """import ./Query.bend as Q
import ./Guard.bend as H
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
""" + ("import ./Requires.bend as Requires\n" if condition else "") + EXTRA + HELPERS + (ANSWERS if capture.predicate else RECORDS), same, answers, f"""
def {law}({given}):
{repeat}  {result}

{alias}def translation({formal}) -> {{M.run({names}) == {evaluated} : {kind}}}:
  same({names})
""", *([proof_search.witness(capture, list(params), condition)] if condition else [])])
    if target is None:
        return script, None
    # The addresses of the inputs follow the inputs.
    pointers = [p for p in target_inputs if p not in params]
    inputs_ = {**params, **{p: "Nat" for p in pointers}, "m": "Nat"}
    machine = Term("Wasm_3a_looped", (
        Term("Target_3a_code"), Term("Target_3a_inputs", tuple(map(var, [*params, *pointers]))), var("m"),
        *machine_limits(capture, target["loops"])))
    runs = induct(plan, "runs", inputs_, machine, source(Term(".Semantics_3a_Modulo", (var("m"),))), "S.Value")
    here = ", ".join(inputs_)
    return script, IMPORTS + f"""import ./Target.bend as T
import ./Capture.bend as C
import ./Guard.bend as H
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./LoopFrames.bend as Frames

{runs}

def T.execution({here}):
{"".join(f"  +{p} = {p}{chr(10)}" for p in inputs_)}  runs({here})
"""
