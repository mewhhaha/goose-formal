"""Propose proofs for queries that call themselves.

The source tree, the model and the emitted code each unfold one call at a
time. The nested calls stay closed, so that one level is a finite tree of
tests, and induction on the number of calls joins the levels. Each helper
splits the test that blocks a goal, or replaces a nested call by its reply.
Bend and BendTT check every proposal against the actual interpreters.
"""

import itertools
import re
import shutil
import sys
import tempfile
from pathlib import Path

import proof_search
from proof_export import exported
from proof_paths import _reduction_lock, replace, terms
from proof_terms import FUNCTION, Book, Neutral, Term, Unsupported, rebuilt
from proof_terms import variables as all_variables

ALIASES = {
    "Semantics": "S", "Goose": "G", "Wasm": "W", "Bits": "B", "Signed": "Z", "Model": "M", "Capture": "C",
    "Target": "T", "Recursion": "Rec", "CallResult": "Out", "Requires": "Req", "Marks": "Marks",
    "RowEdit": "E",
    "Contracts": "K",
}
IMPORTS = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./CallResult.bend as Out
import ./Recursion.bend as Rec
import ./LinkedGuard.bend as Link
"""
WALK, REPLY = "walk", "reply"
# The same two for the query that also checks the conditions of its calls.
OWN = "own_"
WALKS, REPLIES = (WALK, OWN + WALK), (REPLY, OWN + REPLY)
# The condition on the rows of a path, and where its place stands.
PATHS = {"Semantics_3a_walked": 5, "Semantics_3a_toured": 7}
COMPARE = ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32", "Semantics_3a_beside")
TESTS = (
    "Bits_3a_test", "Bits_3a_matches", "Signed_3a_high", "Signed_3a_fits", "Semantics_3a_safe", "Semantics_3a_product__fits",
    "Semantics_3a_negative__equal", "Semantics_3a_bound__safe", "Semantics_3a_walked",
    "Semantics_3a_toured", "Semantics_3a_literal__fits",
)
RUN = "Wasm_3a_dispatch__by."
# The types of terms that several goals may share as a definition.
SHARED = {
    "Semantics_3a_cell": "Nat", "Bits_3a_extend": "Nat", "Semantics_3a_row__at": "List<&2,Nat>",
    "Nat.cmp": "Cmp", "Semantics_3a_beside": "Cmp", "Signed_3a_compare": "Cmp", "Signed_3a_compare32": "Cmp",
    "Cmp.is__eq": "Bool", "Cmp.is__lt": "Bool", "Cmp.is__ge": "Bool", "Bool.not": "Bool", "Bool.and": "Bool",
    ".Semantics_3a_Good": "S.Value", "Semantics_3a_choose": "S.Value", "Semantics_3a_seq": "S.Value",
    "Semantics_3a_binary__with": "S.Value", "Semantics_3a_walked": "Bool", "Semantics_3a_toured": "Bool",
    "Recursion_3a_unless": "Bool", "Recursion_3a_implies": "Bool",
    "Wasm_3a_observe": "S.Value", "CallResult_3a_exact": "S.Value", RUN: "W.Flow", "Wasm_3a_leave": "W.Flow",
    ".Wasm_3a_Record": "W.Slot", ".Wasm_3a_Rows": "W.Slot", ".Wasm_3a_Header": "W.Slot",
    ".Wasm_3a_SetAt": "W.Locals", ".Wasm_3a_Run": "W.Flow", ".Semantics_3a_Route": "S.Route",
    ".Wasm_3a_Step": "W.Code", ".Wasm_3a_Block": "W.Code", ".Wasm_3a_Loop": "W.Code", ".Wasm_3a_Call": "W.Code",
    ".Wasm_3a_IfVoid": "W.Code", ".Wasm_3a_IfElse": "W.Code", ".Wasm_3a_If32": "W.Code", ".Wasm_3a_If64": "W.Code",
}


# Literal products need their bit operations shared as well. If a
# repeated xor contains a product only once, count() sees the product
# only once regardless of how often the xor is printed.
PRODUCT = "Semantics_3a_by__literal"
PRODUCT_PARTS = {
    PRODUCT: "Nat", "Bits_3a_masked": "Nat", "Bits_3a_exclusive": "Nat",
    "Semantics_3a_within": "S.Value", "Semantics_3a_checked": "S.Value",
}


# Terms share their parts, so each part is looked at once.
UNBOUND = {}
# Source trees, environments and records. They get a name only in a proof whose goals repeat them many times.
HEAVY = {**dict.fromkeys((".Goose_3a_Let", ".Goose_3a_If", ".Goose_3a_Block", ".Goose_3a_Step"), "G.Expr"), ".Goose_3a_Bind": "G.Env",
         # What earlier calls of a known function left holds what they were given.
         **dict.fromkeys(("Semantics_3a_recall", ".Semantics_3a_Table", ".Semantics_3a_Buffer"), "S.Atom"),
         "Semantics_3a_answer__bytes": "List<&2,Nat>"}


def var(name):
    return Term("$" + name)


def variables(term):
    """Every variable in a term, also in a continuation that waits for a value."""
    return {name[1:] for name in all_variables(term)}


def unbound(term):
    """The variables of a term without those that its own functions bind."""
    if term.name == "#":
        return frozenset()
    if term not in UNBOUND:
        if term.name == FUNCTION:
            UNBOUND[term] = unbound(term.args[1]) - {term.args[0].name[1:]}
        else:
            own = {term.name[1:]} if term.name.startswith("$") else ()
            UNBOUND[term] = frozenset(own).union(*[unbound(a) for a in term.args])
    return UNBOUND[term]


def head(term):
    return RUN if term.name.startswith(RUN) else term.name


def call(fn, *args):
    return f"{fn}({', '.join(args)})"


class Text:
    """Print terms, with a definition for each large part that recurs."""

    aliases = ALIASES
    # Whether every source tree with a text of this length gets a name.
    light = False
    LONG = 600
    # Whether a value that the rest of a program reads often is written once.
    sharing = False
    # The variables that stand for a part that a step replaces, with their types.
    holes = {}

    def __init__(self, params, prefix, local="", types=(), framed=None):
        self.types = types
        # What a run with a stack frame for each call reduces to.
        self.framed = framed
        self.params = params
        self.prefix = prefix
        self.local = local
        self.product = False
        self.uses = {}
        self.names = {}
        # Terms whose text comes from a statement and never changes.
        self.pinned = set()
        self.definitions = []
        # The variables of the goal that stand for tests, with their types.
        self.tests = {}

    def count(self, term):
        if not term.args or term.name == "#":
            return
        if term.name == PRODUCT:
            self.product = True
        self.uses[term] = self.uses.get(term, 0) + 1
        if self.uses[term] == 1:
            for child in term.args:
                self.count(child)

    def name(self, fn):
        if "_3a_" in fn:
            module, fn = fn.split("_3a_", 1)
            return self.aliases[module] + "." + fn.replace("__", "_")
        if fn.startswith(OWN):
            return fn[len(OWN):]
        return (self.local + fn if fn.startswith((WALK, REPLY)) else fn).replace("__", "_")

    def plain(self, term):
        name = term.name
        if name.startswith("$"):
            return name[1:]
        if name == "#":
            return f"{term.args[0]}n"
        if name == FUNCTION:
            bound, body = term.args
            return f"(+{bound.name[1:]} => {self.show(body)})"
        if name == ".Succ":
            return "1n+" + self.show(term.args[0])
        if name.startswith("Semantics_3a_apply:"):
            return call("S.apply", "~S." + name.split(":")[1].replace("__", "_"), *map(self.show, term.args))
        if name.startswith(RUN):
            code, flow, m, limit, inner, budget = term.args
            if limit == inner == Term("#", (10,)):
                # The callers with a limit for each loop, see proof_calls.py.
                return call("W.looped_within", *map(self.show, (code, flow, m, budget)))
            if limit != inner or budget.name != "#":
                raise Unsupported("a nested call inside a partial run")
            if name == self.framed:
                return call("W.apart_run", *map(self.show, (code, flow, m, limit, budget)))
            if budget != Term("#", (48,)):
                raise Unsupported("a nested call inside a partial run")
            return call("W.limited", *map(self.show, (code, flow, m, limit)))
        args = ", ".join([self.show(a) for a in term.args])
        if name in self.types:
            return self.name(name)
        if name.startswith("."):
            return f"{self.name(name[1:])}{{{args}}}"
        return f"{self.name(name)}({args})"

    def nameable(self, term):
        return True

    heavy = HEAVY

    def lighten(self):
        """Name every long source tree from now on, and write what holds one again."""
        self.light = True
        self.names = {term: text for term, text in self.names.items() if len(text) < self.LONG or term in self.pinned}

    def parts(self, term):
        """How many parts the text of a term has. Terms share their parts, so it can be far longer than they are."""
        sizes, waiting = {}, [term]
        while waiting:
            part = waiting[-1]
            children = [] if part.name == "#" or part in self.names else part.args
            if later := [t for t in children if t not in sizes]:
                waiting += later
                continue
            waiting.pop()
            named = self.uses.get(part, 0) > 1 and head(part) in SHARED and variables(part) <= self.params.keys()
            sizes[part] = 1 if named else 1 + sum(sizes[t] for t in children)
        return sizes[term]

    def waiting(self, term):
        """The call that writes a value and what waits for it, with the value written once, or None.

        The rest of a source program reads what a call answers in many places, and
        each of them can hold an earlier answer in as many. The kernel compares two
        calls of one definition by their arguments, so it compares the answer once.
        """
        if term.name != "Semantics_3a_seq" or term.args[0].name[0] in ".$#" or term.args[0] not in terms(term.args[1]):
            return None
        value = term.args[0]
        written = self.show(value)
        if len(written) <= 60:
            return None
        free = unbound(term)
        name = next(x for x in map("answer{}".format, range(len(free) + 1)) if x not in free)
        rest = replace(term, value, var(name))
        outer, self.holes = self.holes, {**self.holes, name: "S.Value"}
        try:
            self.count(rest)
            text = self.plain(rest)
        finally:
            self.holes = outer
        if self.sharing and not variables(value) & self.holes.keys():
            self.names.setdefault(value, written)
        return self.defined(rest, "S.Value", text, {name: written})

    def defined(self, term, kind, text, given={}):
        """Define a part of the text, and call it with a text for each variable that is given one, or None."""
        free = unbound(term) if self.light else variables(term)
        params = {**self.params, **self.holes, **self.tests} if self.light or self.sharing else self.params
        if self.light:
            # What a continuation waits for is a value.
            params |= {p: "S.Value" for p in sorted(free - params.keys()) if re.fullmatch(r"h\d+", p)}
        params |= dict.fromkeys(given, "S.Value")
        if not free <= set(params):
            return None
        args = [p for p in params if p in free]
        fn = f"{self.prefix}_part{len(self.definitions)}"
        self.definitions.append(f"def {fn}({', '.join(f'+{p}: {params[p]}' for p in args)}) -> {kind}:\n  {text}")
        return call(fn, *(given.get(p, p) for p in args))

    def show(self, term):
        if term in self.names:
            return self.names[term]
        if self.sharing and (text := self.waiting(term)):
            self.names[term] = text
            return text
        text = self.plain(term)
        kind = SHARED.get(head(term))
        if self.product and not kind:
            kind = PRODUCT_PARTS.get(head(term))
        often = self.uses.get(term, 0) > 1 and len(text) > 60
        if self.light and len(text) >= self.LONG:
            kind, often = kind or self.heavy.get(term.name), True
        if kind and often and self.nameable(term):
            text = self.defined(term, kind, text) or text
        self.names[term] = text
        return text


def owned(term):
    """The same term about the query that checks its calls."""
    if not term.args or term.name == "#":
        return term
    name = OWN + term.name if term.name.startswith((WALK, REPLY)) else term.name
    return Term(name, tuple(map(owned, term.args)))


def text_of(book, params=None, prefix="", local=""):
    return Text({} if params is None else params, prefix, local, book.types, book.framed)


class Restart(Exception):
    """A loop needs a wider description of its state."""


class Hypotheses:
    """The facts about nested calls that a proof turns out to need."""

    def __init__(self, prefix, kind):
        self.prefix = prefix
        self.kind = kind
        self.found = {}

    def name(self, args):
        return self.found.setdefault(args, f"{self.prefix}{len(self.found)}")

    def items(self):
        return [(name, args) for args, name in self.found.items()]


def rests(middle, show):
    """What the caller still does, from the innermost block outwards."""
    todo = []
    for block in reversed(middle):
        if block.name.startswith(RUN):
            todo.append(f"Rec.Then{{{show(block.args[0])}}}")
        elif block.name == "Wasm_3a_leave":
            todo.append("Rec.Unblock{}")
        elif block.name == "Wasm_3a_restore":
            todo.append(f"Rec.Keep{{{show(block.args[0])}}}")
        else:
            raise Unsupported(f"a nested call below {block.name}")
    return todo


class Search:
    """Split the tests that block an equality until both sides agree."""

    # A longer goal names its source trees.
    HEAVIEST = 300_000

    def __init__(self, plan, params, prefix, kind="S.Value", local=""):
        self.plan = plan
        self.book = plan.book
        self.params = dict(params)
        self.base = list(params)
        self.prefix = prefix
        self.kind = kind
        self.text = text_of(plan.book, self.params, prefix, local)
        self.text.names.update(plan.shown)
        self.helpers = []
        self.memo = {}
        self.reduced = {}
        self.told = Hypotheses("told", "")
        self.kept = Hypotheses("kept", "")
        self.rounds = Hypotheses("round", "")
        self.fresh = 0
        # The tests decided on the way to the current goal. Code that runs
        # later can repeat one of them.
        self.seen = {}
        self.tests = {}
        # The same tests for error messages.
        self.path = []
        # Proves the kind of a nested reply, where a proof may use it.
        self.known = None
        # A totality proof may fall back on the facts that follow its goal.
        self.total = False
        # What the entry condition asks of the arguments beside the paths.
        self.asked = ()
        # The loop whose locals are open, and what is known about them.
        self.loop = None

    def regrouped(self, left, right):
        """A text that only one side has in these groups, the same text in others, and the proof, or None."""
        return None

    def simplify(self, term):
        if term not in self.reduced:
            self.reduced[term] = joined(self.book.quote(self.book.unquote(term)))
        return self.reduced[term]

    def goal(self, left, right, **tests):
        """The statement of an equality. `tests` has the types of the variables in the place of tests."""
        self.text.tests = tests
        if not self.text.light and self.text.parts(left) + self.text.parts(right) > self.HEAVIEST:
            self.text.lighten()
        text = f"{{{self.text.show(left)} == {self.text.show(right)} : {self.kind}}}"
        if len(text) > self.HEAVIEST and not self.text.light:
            self.text.lighten()
            return self.goal(left, right, **tests)
        return text

    def chain(self, term):
        """Follow a blocked term to the open test inside it."""
        found = [term]
        while found[-1] in self.book.blocked and not self.is_test(found[-1]):
            found.append(self.book.blocked[found[-1]])
        return found

    def is_test(self, term):
        # A walk over a known number of routes still unfolds.
        if term.name == "Semantics_3a_walked":
            return term.args[1].name.startswith("$")
        if term.name == "Semantics_3a_toured":
            return term.args[2 if term.args[1] == Term("#", (0,)) and not term.args[0].name.startswith("$") else 0].name.startswith("$")
        return term.name in (*COMPARE, *TESTS)

    def difference(self, left, right):
        """The first part on which two values disagree."""
        while left.name == right.name and left.name.startswith(".") and len(left.args) == len(right.args):
            left, right = next((a, b) for a, b in zip(left.args, right.args) if a != b)
        return left, right

    # The most text of the lemmas of one search.
    LONGEST = 3_000_000

    def helper(self, params, goal, body):
        name = f"{self.prefix}{len(self.helpers)}"
        head = ", ".join(params)
        self.helpers.append(f"def {name}({head}) ->\n  {goal}:\n{body}")
        if sum(map(len, self.helpers)) > self.LONGEST or len(self.helpers) > 1500:
            raise Unsupported("proof generation limit reached")
        return name

    def scope(self, data, body):
        free = set().union(*map(variables, data), *(
            variables(test) for test, (name, _, _) in self.seen.items() if re.search(rf"\b{name}\b", body)))
        values = [p for p in self.params if p in self.base or p in free]
        facts = []
        for name, kind in self.facts():
            if re.search(rf"\b{name}\b", body):
                facts.append((name, kind))
        return values, facts

    def facts(self):
        facts = [("fits", self.plan.fits(self.loop, "ls"))] if self.loop is not None else []
        for table in (self.told, self.kept, self.rounds):
            facts += [(name, self.fact(table, args)) for name, args in table.items()]
        return facts + [(name, f"{{{case}{{}} == {self.text.show(test)} : {kind}}}")
                        for test, (name, case, kind) in self.seen.items()]

    def fact(self, table, args):
        kind = {id(self.told): "Told", id(self.kept): "Kept", id(self.rounds): "Round"}[id(table)]
        return self.plan.fact(kind, args, self.text, self)

    def prove(self, left, right):
        key = left, right
        if left == right:
            return "{==}"
        if key in self.memo and self.memo[key] is not None:
            # A proof can only use the tests that this path decided too.
            names = {name for name, _, _ in self.seen.values()}
            if not set(re.findall(r"\bseen\d+_\w+\b", self.memo[key])) <= names:
                del self.memo[key]
        if key not in self.memo:
            self.memo[key] = None
            try:
                self.memo[key] = self.step(left, right)
            except Unsupported:
                del self.memo[key]
                raise
        if self.memo[key] is None:
            raise Unsupported("the search repeats a goal")
        return self.memo[key]

    def leaf(self, left, right):
        """Choose the facts that contradict a fault.

        The goal is false on this path, so one of the facts behind it has
        to be false as well. Each one that is looked at doubles the work,
        so try them alone, or next to the promise about a nested call.
        """
        facts, rest = [], left
        while rest.name == "Recursion_3a_unless":
            facts.append(rest.args[0])
            rest = rest.args[1]
        if rest == Term(".True"):
            facts.append(rest)

        def broken(fact):
            fact = fact.args[0] if fact.args else fact
            while fact.name == "Recursion_3a_implies":
                fact = fact.args[1]
            return fact.name == ".False"

        promises = [(i,) for i, fact in enumerate(facts) if broken(fact)]
        # The row of a loop is there, which each fact about its links needs.
        row = tuple(i for i, fact in enumerate(facts) if fact.args and (fact.args[0].name == "Recursion_3a_landed" or fact.args[0] in self.asked))
        others = [(i, *row) for i, fact in enumerate(facts) if not any(t.name in WALKS for t in terms(fact))
                  and (i,) not in promises and i not in row]
        if rest == Term(".True"):
            promises, others = [(len(facts) - 1,)], []
        tries = [*promises, *(p + o for p in promises for o in others)] or others
        if self.total and len(self.plan.conditions) > 1 and rest != Term(".True"):
            # Each condition on a row can owe one of the facts.
            steps = [i for i, in others if any(t.name in PATHS for t in terms(facts[i]))] if not row else []
            tries += [p + (a, b) for p in promises for a, b in itertools.combinations(steps, 2)]
        failed = None
        for choice in tries:
            if len(choice) == len(facts) and rest != Term(".True"):
                return None
            goal = Term(".False")
            for i in sorted(choice, reverse=True):
                goal = Term("Recursion_3a_unless", (facts[i], goal))
            memo, helpers = dict(self.memo), len(self.helpers)
            try:
                proof = self.prove(self.simplify(goal), right)
            except Unsupported as error:
                failed = failed or error
                self.memo = memo
                del self.helpers[helpers:]
                continue
            self.text.count(left)
            show = self.text.show
            keep = ",".join("True{}" if i in choice else "False{}" for i in range(len(facts)))
            body = f"  Rec.picked([{keep}],[{','.join(map(show, facts))}],{proof})\n"
            values, known = self.scope((left, right), body)
            name = self.helper(self.binders(values, known), self.goal(left, right), body)
            return call(name, *values, *(n for n, _ in known))
        raise failed or Unsupported(
            "Safety.total: found no proof that the condition excludes a fault after these tests: " + " ".join(self.path))

    def step(self, left, right):
        if self.total and left.name == "Recursion_3a_unless" and left.args[0].name == "Bool.not":
            if proof := self.leaf(left, right):
                return proof
        a, b = self.difference(left, right)
        for side in (a, b):
            chain = self.chain(side)
            last = chain[-1]
            # Decide where a route leads before asking what follows.
            path = list(chain)
            while last.name in PATHS and last not in self.seen and last.args[PATHS[last.name]] in self.book.blocked:
                chain = self.chain(last.args[PATHS[last.name]])
                path += chain
                last = chain[-1]
            for test in path:
                if test in self.seen:
                    name, case, _ = self.seen[test]
                    return self.rewrite(left, right, test, Term("." + case), name)
            if last.name in PATHS:
                lemma = {".Semantics_3a_Ended": "over", ".Semantics_3a_Missing": "lost"}.get(last.args[PATHS[last.name]].name)
                fact = None
                if last.name == "Semantics_3a_walked":
                    fact = lemma and call(f"Rec.{lemma}", *map(self.text.show, last.args[:5]))
                elif lemma == "lost":
                    fact = call("Rec.tour_lost", *map(self.text.show, (*last.args[:7], last.args[8])))
                elif lemma and last.args[1] == Term("#", (1,)):
                    # A loop can run out of visits before its list ends.
                    fact = call("Rec.tour_over", *map(self.text.show, (last.args[0], *last.args[3:7], last.args[8])))
                if fact:
                    return self.rewrite(left, right, last, Term(".True" if lemma == "over" else ".False"), fact)
            if any(t.name == "Wasm_3a_unroll" for t in chain):
                if self.chain(b)[-1].name != WALK:
                    continue
                return self.repeated(left, right, chain)
            if last.name == "$ls" and chain[-2].name in ("Wasm_3a_get", "Wasm_3a_shared"):
                return self.local(left, right, chain[-2])
            if last.name.startswith("$") and self.params[last.name[1:]] == "W.Code":
                below = Term("Wasm_3a_shared", (var("ls"),))
                if self.loop is not None and any(t == below for t in terms(chain[-2])):
                    return self.local(left, right, below)
                return self.returned(left, right, chain)
            if last.name in WALKS and (values := self.plan.open_values(last)):
                # A nested call also faults with one of its arguments.
                i, value = values[0]
                if value.name == ".Semantics_3a_Fault":
                    return self.rewrite(left, right, last, value, self.missed(last, i))
                chain = self.chain(values[0][1])
                last = chain[-1]
            if last.name in WALKS:
                return self.replied(left, right, last)
            if last.name in COMPARE:
                if len(chain) > 1 and (proof := self.inside(chain[-2])):
                    return self.rewrite(left, right, chain[-2], Term(".True"), proof)
                if pair := self.signs(left, right, last):
                    return self.rewrite(left, right, *pair)
                if other := self.alike(chain[-2] if len(chain) > 1 else last):
                    return self.rewrite(left, right, *other)
                return self.split(left, right, *self.comparison(left, right, chain))
            if self.is_test(last) or last.name.startswith("$") and self.params[last.name[1:]] == "Bool":
                return self.split(left, right, last, "Bool", (".True", ".False"))
            if last.name.startswith(REPLIES):
                return self.answer(left, right, last)
        if other := self.regrouped(left, right):
            return self.rewrite(left, right, *other)
        path = " ".join(self.path)
        if self.total and (a.name, b.name) == (".False", ".True"):
            raise Unsupported(f"Safety.total: found no proof that the condition excludes a fault after these tests: {path or 'none'}")
        raise Unsupported(f"{self.prefix}: no test decides {self.text.show(a)[:400]} == {self.text.show(b)[:400]}, after: {path}")

    def comparison(self, left, right, chain):
        """Prefer a Boolean test when no other test uses its comparison."""
        test, order = chain[-2:]
        if test.name.startswith("Cmp.is__"):
            whole = [t for side in (left, right) for t in terms(replace(side, test, Term(".True")))]
            if order not in whole:
                return test, "Bool", (".True", ".False")
        return order, "Cmp", (".LT", ".EQ", ".GT")

    def shown(self, goal):
        """Prove a Boolean test from one that this path decided."""
        for test, (name, case, _) in self.seen.items():
            if self.simplify(replace(goal, test, Term("." + case))) == Term(".True"):
                return f"(%{name} : {{True{{}} == {self.text.show(replace(goal, test, var('_')))} : Bool}} {{==}})"
        return None

    def inside(self, test):
        """A signed test `0 <= i && i < n` also bounds the row that is read."""
        if test.name != "Cmp.is__lt" or test.args[0].name != "Nat.cmp":
            return None
        i, n = test.args[0].args
        show = self.text.show
        zero = Term("#", (0,))
        order = Term("Signed_3a_compare", (i, n))
        below = self.shown(Term("Cmp.is__lt", (order,)))
        if below is None:
            below = self.shown(Term("Bool.not", (Term("Cmp.is__ge", (order,)),)))
            below = below and f"Rec.short({show(order)},{below})"
        if below is None:
            return None
        sign = Term("Signed_3a_compare", (i, zero))
        above = self.shown(Term("Cmp.is__ge", (sign,)))
        narrow = None
        if i.name == "Bits_3a_extend" and i.args[:2] == (Term("#", (31,)), Term("#", (32,))):
            # The link may be tested before it is widened.
            narrow = Term("Signed_3a_compare32", (i.args[2], zero))
        if above is None and narrow and (above := self.shown(Term("Cmp.is__ge", (narrow,)))):
            above = f"Rec.widened_link({show(i.args[2])},{above})"
        if above is None:
            passed = lambda order: Term("Bool.not", (Term("Cmp.is__lt", (order,)),))
            above = self.shown(passed(sign))
            if above is None and narrow:
                above = self.shown(passed(narrow))
                above = above and f"Rec.widened({show(i.args[2])},{above})"
            above = above and f"Rec.upward({show(sign)},{above})"
        return above and f"Rec.inside({show(i)},{show(n)},{above},{below})"

    def alike(self, test):
        """A field that equals an earlier field or a number passes the same tests."""
        if test.name != "Cmp.is__eq" or test.args[0].name != "Nat.cmp" or test.args[0].args[1].name != "#":
            return None
        field, value = test.args[0].args
        known = [(*other.args[0].args, name) for other, (name, case, _) in self.seen.items()
                 if case == "True" and other.name == "Cmp.is__eq" and other.args[0].name == "Nat.cmp"]
        lemma = lambda first, second, name: f"Rec.equal_test({', '.join(map(self.text.show, (first, second, value)))},{name})"
        for first, second, name in known if self.total else ():
            if second == field:
                return test, Term(test.name, (Term("Nat.cmp", (first, value)),)), lemma(first, field, name)
        for first, number, name in known:
            if first == field and number.name == "#":
                same = Term(test.name, (Term("Nat.cmp", (number, value)),))
                return test, same, f"Equal.sym(Bool,{self.text.show(test)},{self.text.show(same)},{lemma(field, number, name)})"
        return None

    def signs(self, left, right, test):
        """A link may be tested before and after it is widened."""
        zero = Term("#", (0,))
        if test.name == "Nat.cmp" or test.args[1] != zero:
            return None
        field = test.args[0]
        widths = Term("#", (31,)), Term("#", (32,))
        if test.name == "Signed_3a_compare":
            if field.name != "Bits_3a_extend" or field.args[:2] != widths:
                return None
            field = field.args[2]
        narrow = Term("Signed_3a_compare32", (field, zero))
        wide = Term("Signed_3a_compare", (Term("Bits_3a_extend", (*widths, field)), zero))
        other = wide if test == narrow else narrow
        lemma = f"Link.zero({self.text.show(field)})"
        if test == narrow and wide in self.seen:
            return narrow, wide, f"Equal.sym(Cmp,{self.text.show(narrow)},{self.text.show(wide)},{lemma})"
        if narrow not in self.seen and not any(t == other for side in (left, right) for t in terms(side)):
            return None
        return wide, narrow, lemma

    def rewrite(self, left, right, before, after, lemma):
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(left, right)
        motive = self.goal(replace(left, before, var("_")), replace(right, before, var("_")))
        rest = self.prove(*(self.simplify(replace(x, before, after)) for x in (left, right)))
        body = f"  %{lemma} : {motive}\n  {rest}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper(self.binders(values, facts), goal, body)
        return call(name, *values, *(n for n, _ in facts))

    def binders(self, values, facts):
        return [f"+{v}: {self.params[v]}" for v in values] + [f"+{n}: {t}" for n, t in facts]

    def decided_case(self, *sides):
        """Prove a goal in which a test has just been decided."""
        return self.prove(*map(self.simplify, sides))

    def named_as(self, goal, old, new):
        """Called when a goal gets `new` in the place of the variable `old`."""

    def split(self, left, right, test, kind, cases, *, right_case=None):
        """Decide a test, optionally keeping later uses in the right program open."""
        if test.name.startswith("$"):
            self.named_as(left, test, var("test"))
        self.text.count(left)
        self.text.count(right)
        open_ = var("test")
        if right_case is None:
            right_case = lambda value: replace(right, test, value)
        goal = self.goal(replace(left, test, open_), right_case(open_), test=kind)
        body = "  match test:\n"
        key = f"seen{self.tests.setdefault(test, len(self.tests))}"
        used = False
        for case in cases:
            value = Term(case)
            # The routes are in the condition already, so name only its rows.
            shown = "the next rows are allowed" if test.name in PATHS else test.brief()
            self.path.append(f"{shown} = {case[1:]};")
            before = self.seen
            name = f"{key}_{case[1:]}"
            self.seen = {**before, test: (name, case[1:], kind)}
            self.named_as(replace(left, test, open_), open_, value)
            try:
                proof = self.decided_case(replace(left, test, value), right_case(value))
            finally:
                self.seen = before
                self.path.pop()
            if re.search(rf"\b{name}\b", proof):
                used = True
                proof = re.sub(rf"\b{name}\b", "seen", proof)
            body += f"    case {case[1:]}{{}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        seen = [f"+seen: {{test == {self.text.show(test)} : {kind}}}"] if used else []
        if used:
            values = [p for p in self.params if p in values or p in variables(test)]
        name = self.helper([*self.binders(values, facts), f"+test: {kind}", *seen], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(test), *(["{==}"] if used else []))

    def answer(self, left, right, reply):
        """A nested query either faults or has an answer."""
        self.text.count(left)
        self.text.count(right)
        open_ = var("test")
        goal = self.goal(replace(left, reply, open_), replace(right, reply, open_), test=f"Maybe<&2,{self.plan.answer}>")
        answer = f"a{self.fresh}"
        self.fresh += 1
        some = lambda pattern, value: (f"Some{{{pattern}}}", Term(".Some", (value,)))
        if self.plan.kind == "numeral":
            sign = f"s{answer[1:]}"
            self.params |= {answer: "Nat", sign: "Bool"}
            cases = [some(f"Rec.Exactly{{+{answer}}}", Term(".Recursion_3a_Exactly", (var(answer),))),
                     some(f"Rec.Constant{{+{sign},+{answer}}}", Term(".Recursion_3a_Constant", (var(sign), var(answer))))]
        else:
            self.params[answer] = self.plan.answer
            cases = [some(f"+{answer}", var(answer))]
        body = "  match test:\n"
        for pattern, value in (*cases, ("None{}", Term(".None"))):
            proof = self.prove(*(self.simplify(replace(x, reply, value)) for x in (left, right)))
            body += f"    case {pattern}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), f"+test: Maybe<&2,{self.plan.answer}>"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(reply))

    def empty_loop(self, left, right, walk):
        """A missing first link can skip the loop before its first round.

        Keep this literal -1 separate from the word that carries a live
        cursor. Widening both to the same variable would lose its type.
        Unfold one round to check the exit, then split the visit budget.
        """
        if not self.plan.loops or walk.name != WALK:
            return None
        fuel, stage, visits, total, policy, *state = walk.args
        if (stage.args[0] >= self.plan.loops or fuel.name != ".Succ"
                or visits != var("all") or total != visits):
            return None
        size = len(self.plan.locals_)
        zero = Term("#", (0,))
        missing = Term(".Semantics_3a_Limit", (Term(".True"), zero))
        if Term(".Semantics_3a_Good", (missing,)) not in state[:size]:
            return None
        level = self.plan.level(stage.args[0], fuel.args[0], var("f"), policy, state[:size], state[size:])
        result = self.plan.normal(level)
        if result.name != ".Semantics_3a_Good" or result.args[0].name != ".Semantics_3a_Bit":
            return None
        # No visits gives a fault. For totality the entry condition has
        # to rule out this case even though the cursor is already at -1.
        empty = "{==}"
        if self.total:
            goal = replace(left, walk, Term(".Semantics_3a_Fault"))
            empty = self.prove(self.simplify(substitute(goal, {"all": zero})), right)
        body = f"  match all:\n    case 0n: {empty}\n    case 1n+_: {{==}}\n"
        params, facts = self.scope((left, right), body)
        name = self.helper(self.binders(params, facts), self.goal(left, right), body)
        return call(name, *params, *(n for n, _ in facts))

    def replied(self, left, right, walk):
        if proof := self.empty_loop(left, right, walk):
            return proof
        stage, args = self.plan.read(walk)
        value = self.plan.reply_value(walk, stage, args)
        if walk.name != WALK:
            value = owned(value)
        key = stage, walk.args[2] if self.plan.loops else None, args
        fact = self.known(walk, stage, args) if self.known else self.kept.name(key)
        return self.rewrite(left, right, walk, value, fact)

    def missed(self, walk, i):
        # The arguments after the one that faults may be anything.
        values = [*self.plan.passed_values(walk)]
        args = (*self.plan.arguments(values, i), *values[i + 1:])
        head = (walk.args[0], walk.args[3], walk.args[4]) if self.plan.loops else walk.args[:2]
        return call((self.text.local if walk.name == WALK else "") + f"missed{i}", *map(self.text.show, (*head, *args)))

    def local(self, left, right, read):
        """Read a local that every round of the loop leaves the same."""
        if read.name == "Wasm_3a_shared":
            at, value = f"Rec.below(loop{self.loop}_count()", Term(".Wasm_3a_BaseLocals")
        else:
            at = f"Rec.slot({self.plan.slot(self.loop, read.args[1].args[0])}n"
            value = self.plan.slot_pattern(self.loop, read.args[1].args[0])
        name = f"loop{self.loop}"
        lemma = (f"{at},{name}_values({', '.join([*self.plan.passed, *self.plan.cursors_of(self.loop)])}),"
                 f"{name}_kept(ls),fits)")
        return self.rewrite(left, right, read, value, lemma)

    def repeated(self, left, right, chain):
        """The rounds of a loop that are left answer the whole query."""
        at = next(i for i, t in enumerate(chain) if t.name == "Wasm_3a_unroll")
        observe, *middle, run = chain[:at]
        visits, body = chain[at].args
        start = run.args[1]
        if (observe != left or right.name != WALK or start.name != ".Wasm_3a_Run"
                or start.args[1] != Term(".Wasm_3a_EmptyStack") or not self.plan.frame and start != self.plan.started(start.args[0])):
            raise Unsupported("a loop that is not the last step of its query")
        if right.args[2] != visits:
            raise Unsupported("a loop with another number of visits")
        if proof := self.empty_loop(left, right, right):
            return proof
        stage, args = self.plan.read(right)
        # A block with nothing after it does not count, see Rec.trim.
        whole = middle
        middle = [t for t in middle if not (t.name.startswith(RUN) and t.args[0].name == ".Wasm_3a_End")]
        self.plan.site(stage, middle, body, start, args)
        self.text.count(left)
        show = self.text.show
        fact = self.rounds.name((stage, visits, args, run.args[1].args[0]))
        body = f"  %{self.known(right, stage, args)} : {self.goal(left, var('_'))}\n"
        here = ", ".join(map(show, (var("kc"), var("all"), *map(var, self.plan.passed))))
        rest = f"loop{stage}_rest({here})"
        flow = self.plan.runs(f"W.unroll({show(visits)},loop{stage}_body(kc,all))", self.plan.starts(stage, show(start.args[0])))
        value = show(self.plan.reply_value(right, stage, args).args[0])
        root = "True{}" if observe.name == "Wasm_3a_observe" else "False{}"
        if middle != whole:
            rest = f"[{','.join(rests(whole, show))}]"
            fact = f"{self.plan.lemmas}.trimmed({rest},{flow},{value},m,{self.plan.limit},{fact})"
        if root == "True{}":
            fact = f"Rec.outside({self.plan.lemmas}.carry({rest},{flow},m,{self.plan.limit}),{value},{fact})"
        body += f"  {fact}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper(self.binders(values, facts), self.goal(left, right), body)
        return call(name, *values, *(n for n, _ in facts))

    def returned(self, left, right, chain):
        """Continue the emitted code with the reply of its nested call."""
        observe, *middle, run, _ = chain
        if observe != left or observe.name not in ("Wasm_3a_observe", "CallResult_3a_exact"):
            raise Unsupported(f"a nested call below {observe.name}")
        *blocks, resume = middle
        caller = blocks.pop() if self.plan.frame and blocks and blocks[-1].name == "Wasm_3a_give__back" else None
        if resume.name != "Wasm_3a_resume" or not run.name.startswith(RUN):
            raise Unsupported(f"a nested call below {resume.name}")
        todo = rests(blocks, self.text.show)
        locals_ = resume.args[1]
        args = self.plan.machine_arguments(run)
        walk = self.plan.nested_walk(var("k"), self.plan.modulo, self.plan.values(args))
        value = self.plan.reply_value(walk, self.plan.loops, args)
        flow = Term("Recursion_3a_back", (value.args[0], locals_))
        if self.plan.frame:
            if caller is None:
                raise Unsupported("a nested call without a frame of its own")
            flow = Term("Wasm_3a_give__back", (caller.args[0], flow))
        for block in reversed(blocks):
            at = next(i for i, x in enumerate(block.args) if self.plan.is_flow(x))
            flow = Term(block.name, (*block.args[:at], flow, *block.args[at + 1:]))
        after = self.simplify(Term(observe.name, (flow,)))
        goal_right = self.simplify(replace(right, walk, value))
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(left, right)
        rest = self.prove(after, goal_right)
        show = self.text.show
        fact = self.told.name(args)
        body = ""
        if goal_right != right:
            motive = self.goal(left, replace(right, walk, var("_")))
            body += f"  %{self.known(walk, self.plan.loops, args)} : {motive}\n"
        root = "True{}" if observe.name == "Wasm_3a_observe" else "False{}"
        state = f"{show(caller.args[0])}," if caller else ""
        body += (f"  {self.plan.lemmas}.passes({root},[{','.join(todo)}],{state}{show(run)},{show(locals_)},{show(value.args[0])},m,"
                 f"{self.plan.limit},{show(goal_right)},{fact},{rest})\n")
        values, facts = self.scope((left, right), body)
        name = self.helper(self.binders(values, facts), goal, body)
        return call(name, *values, *(n for n, _ in facts))


def same(pattern, term, found):
    """Match the inputs of a nested call against those of the entry."""
    if pattern.name.startswith("$"):
        name = pattern.name[1:]
        return found.setdefault(name, term) == term
    if pattern.name != term.name or len(pattern.args) != len(term.args):
        return False
    if pattern.name == "#":
        return pattern == term
    return all(same(a, b, found) for a, b in zip(pattern.args, term.args))


class Plan:
    """The parts of one recursive query that its proofs share.

    A query runs in stages. Stage 0 up to the number of loops minus one
    are its loops, where a loop only starts one of a lower stage. The last
    stage is the entry of a call.
    """

    # The bytes of the stack frame that each call has.
    frame = None

    def __init__(self, book, capture, model, tree=None, constants=False, within=None):
        self.book = book
        self.within = within
        self.lemmas = "Rec" if within is None else "Nested"
        book.fuel, book.nodes = 30_000_000, 60_000_000
        self.model = model
        self.types = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
        self.names = list(self.types)
        if not capture.predicate and capture.results != [5]:
            raise Unsupported("expected a recursive query that answers true or false, or an i64")
        # How the proofs name the answer, and how the laws state it.
        if capture.predicate:
            self.answer, self.kind, self.wrap, self.read_answer = "Bool", "bit", "bit", "S.predicate"
            self.result, self.atom, self.some = "Maybe<&2,Bool>", "Bool", "Some"
        else:
            self.answer, self.kind, self.wrap, self.read_answer = "Nat", "word", "count", "Rec.number"
            if constants:
                self.answer, self.kind, self.wrap, self.read_answer = "Rec.Numeral", "numeral", "counted", "Rec.numeral"
            self.result, self.atom, self.some = "S.Value", "S.Atom", "S.Good"
        self.modulo = Term(".Semantics_3a_Modulo", (var("m"),))
        self.exact = Term(".Semantics_3a_Exact")
        self.tree = tree or book.quote(book.invoke("Capture_3a_tree", ()))
        deep = self.tree.args[0]
        if self.tree.name != ".Goose_3a_Block" or deep.name not in (".Goose_3a_LimitedRows", ".Goose_3a_Limited"):
            raise Unsupported("expected a query bounded by its rows or by a depth")
        # The last depth, for a query that stops after it.
        self.last = deep.args[0].args[0] if deep.name == ".Goose_3a_Limited" else None
        self.walks = [t for t in ordered(deep.args[2]) if t.name == ".Goose_3a_Walk"]
        self.loops = len(self.walks)
        if self.loops > 2:
            raise Unsupported("expected at most two loops. A query with more needs a handwritten proof")
        self.body = self.opened(deep.args[2])
        book.opaque |= {*WALKS, *REPLIES, *(f"{reply}{j}" for reply in REPLIES for j in range(self.loops))}
        inputs = book.quote(book.invoke("Capture_3a_inputs", tuple(map(var, self.names))))
        self.slots, self.inputs = [], []
        while inputs.name == ".Goose_3a_Bind":
            self.slots.append(inputs.args[0])
            self.inputs.append(inputs.args[1])
            inputs = inputs.args[2]
        # Parameters in the order of a call, which binds the last one outside.
        self.slots.reverse()
        self.inputs.reverse()
        # The entry can take a number modulo 2^64. The proofs are about any
        # number there, since a nested call passes its value on as it is.
        self.reduced = {t.args[1].name[1:]: t for v in self.inputs for t in v.args if t.name == ".Semantics_3a_Word"
                        for t in t.args if t.name == "Bits_3a_low" and t.args[0] == Term("#", (64,)) and t.args[1].name[0] == "$"}
        self.inputs = list(map(self.plain, self.inputs))
        self.values_ = [f"v{i}" for i in range(len(self.slots))]
        self.depth = None
        if self.last is not None:
            value = self.inputs[-1]
            if value.name != ".Semantics_3a_Good" or value.args[0].args[0].name[1:] not in self.reduced:
                raise Unsupported("expected the depth as the last number")
            self.depth = value.args[0].args[0].name[1:]
        # One call for each row, and one for the end of the path.
        self.budget = self.rows(*deep.args[:2]) if self.last is None else Term("#", (self.last + 1,))
        self.more = {"all": "Nat"} if self.loops else {}
        if self.loops:
            tables = {w.args[:2] for w in self.walks}
            if len(tables) > 1:
                raise Unsupported("expected loops over the links of one table")
            self.visits = self.rows(*tables.pop())
        # The local names that a loop can read, and those of each loop.
        self.local_slots, self.reach = [], {}
        self.turns, self.calls, self.scopes = {}, {}, {}
        self.explore()
        self.locals_ = [f"l{s.args[0]}" for s in self.local_slots]
        # The state of each loop: its values in the source, and what the
        # emitted code keeps in its locals.
        self.patterns, self.sites, self.needed = {}, {}, {}
        # Terms with a definition of their own in the proofs.
        self.shown = {}
        self.conditions = []
        # The typed calls of each stage.
        self.asks = {}
        self.cursors = [f"c{i}" for i in range(4)] if self.loops else []

    def plain(self, term):
        """The same term about numbers that the entry has already reduced."""
        for name, value in self.reduced.items():
            term = replace(term, value, var(name))
        return term

    def entry(self, show):
        """The arguments of a theorem about the entry."""
        return [show(self.reduced.get(n, var(n))) for n in self.names]

    def rows(self, record, table):
        value = self.inputs[self.slots.index(record)]
        calls = self.normal(Term("Semantics_3a_visits", (Term("Semantics_3a_member", (value, table)),)))
        if calls.name != ".Succ":
            raise Unsupported("expected a bound by the rows of a table")
        return calls.args[0]

    def rows_of(self, args):
        return substitute(self.budget, dict(zip(self.names, args)))

    def normal(self, term):
        return joined(self.book.quote(self.book.unquote(term)))

    def opened(self, term):
        """The body, where each loop has the same open number of rounds."""
        if not term.args or term.name == "#":
            return term
        args = tuple(map(self.opened, term.args))
        if term.name == ".Goose_3a_Walk":
            return Term("Goose_3a_walk", (var("all"), *args[2:]))
        return Term(term.name, args)

    def bound(self, values, rest):
        env = rest
        for slot, value in zip(self.slots, values):
            env = Term(".Goose_3a_Bind", (slot, value, env))
        return env

    def nested(self, walk, visits):
        """What is left of a loop whose body holds the nested calls."""
        zero = Term("#", (0,))
        rounds = Term("Goose_3a_walk", (visits, *walk.args[1:]))
        return Term("Goose_3a_plug", (rounds, zero, Term("Goose_3a_descend", (var("k"), zero, self.body))))

    def explore(self):
        """Name the calls in each stage of the source."""
        # A loop comes before the ones after it, which get lower stages.
        self.shapes = [self.opened(w) for w in reversed(self.walks)]
        fuel = Term(".Succ", (var("k"),))
        env = self.bound(map(var, self.values_), var("e"))
        level = Term("Goose_3a_execute", (Term("Goose_3a_descend", (fuel, Term("#", (0,)), self.body)), env, var("p")))
        self.found = []
        self.stage(self.loops, level, var("e"))
        known = {s for scope in self.reach.values() for s in scope}
        self.local_slots = sorted(known - set(self.slots), key=lambda s: s.args[0])
        if set(self.reach) != set(range(self.loops)):
            raise Unsupported("a loop that its query never reaches")

    def stage(self, stage, run, rest):
        self.calls[stage], self.scopes[stage] = [], []
        self.here = stage
        turn = self.abstracted(self.normal(run))
        self.turns[stage] = turn
        for call_, env in list(zip(self.calls[stage], self.scopes[stage])):
            if call_[0] == self.loops or call_[0] in self.turns:
                continue
            j = call_[0]
            run = self.nested(self.shapes[j], Term(".Succ", (var("f"),)))
            self.stage(j, Term("Goose_3a_execute", (run, var("e"), var("p"))), var("e"))

    def match_model(self, count):
        """Find which local name each number of a loop in the model stands for.

        The capture has a slot for each local. The model gives two locals the
        same number when no path has both.
        """
        size = count - len(self.slots)
        fault = Term(".Semantics_3a_Fault")
        self.model_locals = {self.loops: [None] * size}
        name = "Model_3a_" + self.model.replace("_", "__")
        todo = [self.loops] if self.loops else []
        while todo:
            stage = todo.pop()
            here = [var(n) if n else fault for n in self.model_locals[stage]]
            visits = Term(".Succ", (var("f"),)) if stage < self.loops else Term("#", (0,))
            level = self.normal(Term(name, (Term(".Succ", (var("k"),)), Term("#", (stage,)), visits, *here, *map(var, self.values_))))
            for call_ in terms(level):
                if call_.name != name or call_.args[1] == Term("#", (self.loops,)):
                    continue
                j = call_.args[1].args[0]
                if j in self.model_locals:
                    continue
                known = next(self.called(stage, i)[2] for i, c in enumerate(self.calls[stage]) if c[0] == j)
                # The capture keeps the policy open. A guard selecting the
                # initial cursor uses the model's exact arithmetic here.
                known = [self.normal(substitute(v, {"p": self.exact})) if "p" in variables(v) else v for v in known]
                # Names that the loop reads, in the order of the source.
                names, found = list(self.locals_), []
                for value in reversed(call_.args[3:3 + size]):
                    at = next((i for i in reversed(range(len(names))) if value != fault and known[i] == value), None)
                    found.append(None if at is None else names[at])
                    names = names if at is None else names[:at]
                self.model_locals[j] = found[::-1]
                todo.append(j)
        if set(self.model_locals) != set(range(self.loops + 1)) and self.loops:
            raise Unsupported("a loop that the model never reaches")
        # Most queries have the same names in both.
        self.same_names = not self.loops or all(self.model_locals[j] == self.locals_ for j in range(self.loops))

    def model_values(self, stage, values):
        """The values of the model's locals, from those of the capture."""
        if self.same_names:
            return list(values)
        found = dict(zip(self.locals_, values))
        return [found[n] if n else "S.Fault{}" for n in self.model_locals[stage]] + list(values[len(self.locals_):])

    def bindings(self, env):
        found = {}
        while env.name == ".Goose_3a_Bind":
            found.setdefault(env.args[0], env.args[1])
            env = env.args[2]
        if env != var("e"):
            raise Unsupported("an unknown scope")
        return found

    def abstracted(self, term):
        if term.name == "Goose_3a_execute":
            tree, env, _ = term.args
            if tree.name == "Goose_3a_plug" and tree.args[0].name == "Goose_3a_walk":
                return self.round(tree, env)
            if tree.name != "Goose_3a_descend" or tree.args[0] != var("k"):
                raise Unsupported("an open tree besides the nested call")
            args, whole = [], env
            for slot in reversed(self.slots):
                if env.name != ".Goose_3a_Bind" or env.args[0] != slot:
                    raise Unsupported("a nested call binds other names")
                args.append(env.args[1])
                env = env.args[2]
            return self.child((self.loops, None, tuple(reversed(args))), env)
        if not term.args or term.name == "#":
            return term
        return Term(term.name, tuple(map(self.abstracted, term.args)))

    def round(self, tree, env):
        visits, *shape = tree.args[0].args
        j = next((j for j, w in enumerate(self.shapes) if tree == self.nested(w, visits)), None)
        if j is None or visits not in (var("all"), var("f")) or j > self.here or j == self.here and visits != var("f"):
            raise Unsupported("a loop in an unexpected place")
        here = self.bindings(env)
        scope = set(here) | self.reach.get(self.here, set())
        if self.here == self.loops:
            scope |= set(self.slots)
        if self.reach.setdefault(j, scope) != scope:
            raise Unsupported("a loop that sees other names each time")
        return self.child((j, visits, tuple(sorted(here.items(), key=lambda x: x[0].args[0]))), env)

    def child(self, key, env):
        for _, nested in key[2] if key[1] is not None else enumerate(key[2]):
            if any(t.name == "Goose_3a_execute" for t in terms(nested)):
                raise Unsupported("a nested call inside the argument of another")
        calls = self.calls[self.here]
        for i, known in enumerate(calls):
            if known == key:
                return var(f"c{i}")
        calls.append(key)
        self.scopes[self.here].append(env)
        return var(f"c{len(calls) - 1}")

    # A loop reads its names from an open scope. Give them the same names
    # as the parameters of the stage.
    def named(self, term):
        if term.name == "Goose_3a_lookup" and term.args[0] == var("e"):
            return self.name_of(term.args[1])
        if not term.args or term.name == "#":
            return term
        return Term(term.name, tuple(map(self.named, term.args)))

    def name_of(self, slot):
        return var(self.values_[self.slots.index(slot)] if slot in self.slots else f"l{slot.args[0]}")

    def called(self, stage, i):
        """The stage, the visits and the values of a call in a stage."""
        j, visits, args = self.calls[stage][i]
        if j == self.loops:
            return j, Term("#", (0,)), [Term(".Semantics_3a_Fault")] * len(self.locals_), list(map(self.named, args))
        found = {s: self.named(v) for s, v in args}
        missing = (lambda s: self.name_of(s)) if stage < self.loops else (lambda s: Term(".Semantics_3a_Fault"))
        return (j, visits, [found.get(s) or missing(s) for s in self.local_slots],
                [found.get(s) or self.name_of(s) for s in self.slots])

    def walk(self, n, stage, visits, policy, locals_, values):
        if not self.loops:
            return Term(WALK, (n, policy, *values))
        return Term(WALK, (n, Term("#", (stage,)), visits, var("all"), policy, *locals_, *values))

    def nested_walk(self, n, policy, values):
        return self.walk(n, self.loops, Term("#", (0,)), policy, [Term(".Semantics_3a_Fault")] * len(self.locals_), values)

    def turn(self, stage):
        """One level, with a variable for each call.

        A nested call evaluates its arguments before its body, so the
        variable also stands for those tests.
        """
        term = self.turns[stage]
        for i, (j, _, args) in enumerate(self.calls[stage]):
            if j == self.loops:
                term = replace(term, self.entered(var(f"c{i}"), args), var(f"c{i}"))
        term = self.named(term)
        return self.entered(term, map(var, self.values_)) if stage == self.loops else term

    def level(self, stage, fuel, visits, policy, locals_, values):
        """One level of the query, with its calls closed."""
        found = dict(zip([*self.locals_, *self.values_], [*locals_, *values]), p=policy, f=visits)
        for i in range(len(self.calls[stage])):
            j, rounds, ls, vs = self.called(stage, i)
            if j == self.loops and fuel == Term("#", (0,)):
                nested = self.entered(Term(".Semantics_3a_Fault"), vs)
            else:
                nested = self.walk(fuel if j == self.loops else Term(".Succ", (fuel,)), j, rounds, var("p"), ls, vs)
            found[f"c{i}"] = substitute(nested, {k: v for k, v in found.items() if not k.startswith("c")})
        return substitute(self.turn(stage), found)

    def entered(self, term, args):
        for value in reversed(list(args)):
            term = Term("Semantics_3a_seq", (value, term))
        return term

    def values(self, args):
        return [substitute(v, dict(zip(self.names, args))) for v in self.inputs]

    def state(self, stage, args=None):
        """The values of a stage as terms of the parameters and cursors."""
        if stage == self.loops:
            values = self.inputs
            locals_ = [Term(".Semantics_3a_Fault")] * len(self.locals_)
        else:
            pattern = self.patterns.get(stage)
            if pattern is None:
                raise Unsupported("a loop whose values are not known yet")
            locals_, values = pattern[:len(self.locals_)], pattern[len(self.locals_):]
        if args is not None:
            names = dict(zip(self.scope(stage), args))
            locals_, values = ([substitute(v, names) for v in x] for x in (locals_, values))
        return list(locals_), list(values)

    def cursors_of(self, stage):
        if stage == self.loops:
            return []
        used = set().union(*map(variables, self.patterns[stage]))
        return [c for c in self.cursors if c in used]

    def scope(self, stage):
        """The typed variables that describe a stage."""
        if stage == self.loops:
            return self.names
        return [*self.names, *self.cursors_of(stage)]

    def read(self, walk):
        """Read the typed variables of a call from its source values."""
        if not self.loops:
            return 0, self.arguments(walk.args[2:])
        stage = walk.args[1].args[0]
        values = walk.args[5:]
        if stage == self.loops:
            return stage, self.arguments(values[len(self.locals_):])
        pattern = self.patterns.get(stage)
        if pattern is None:
            self.patterns[stage] = values
            raise Restart
        found = {n: var(n) for n in self.names}
        if not all(same(a, b, found) for a, b in zip(pattern, values)):
            self.patterns[stage] = self.widened(pattern, values)
            raise Restart
        return stage, tuple(found[n] for n in self.scope(stage))

    def widened(self, pattern, values):
        names = {}

        def join(a, b):
            if a == b:
                return a
            if a.name in {"$" + c for c in self.cursors}:
                return names.setdefault(a, a)
            if a.name == b.name and a.name.startswith(".") and len(a.args) == len(b.args) and a.args:
                return Term(a.name, tuple(map(join, a.args, b.args)))
            used = {t.name[1:] for t in names.values()} | set().union(*map(variables, pattern))
            fresh = next((c for c in self.cursors if c not in used), None)
            if fresh is None:
                raise Unsupported("a loop with more state than expected")
            return names.setdefault((a, b), var(fresh))
        return tuple(map(join, pattern, values))

    def passed_values(self, walk):
        return walk.args[5 + len(self.locals_):] if self.loops else walk.args[2:]

    def open_values(self, walk):
        """The arguments of a nested call that still depend on a test."""
        if self.loops and walk.args[1].args[0] != self.loops:
            return []
        values = self.passed_values(walk)
        return [(i, v) for i, v in enumerate(values) if v.name != ".Semantics_3a_Good"]

    def arguments(self, values, missing=None):
        """Read the parameters of a nested call from its source values."""
        found = {}
        if missing is not None:
            found = {n: Term("#", (0,)) for v in self.inputs[missing:] for n in variables(v)}
        if not all(same(a, b, found) for a, b in list(zip(self.inputs, values))[:missing]):
            raise Unsupported("a nested call passes other values: "
                              + ", ".join(v.brief()[:200] for v in values))
        return tuple(found[n] for n in self.names)

    def reply_value(self, walk, stage, args):
        """The reply that stands for a call in the source."""
        if not self.loops:
            head = walk.args[:2]
        elif stage == self.loops:
            head = walk.args[0], walk.args[3], walk.args[4]
        else:
            head = walk.args[0], *walk.args[2:5]
        reply = Term(REPLY if stage == self.loops else f"{REPLY}{stage}", (*head, *args))
        return Term("Recursion_3a_of", (Term(f"Recursion_3a_{self.wrap}", (reply,)),))

    # What the emitted code keeps in its locals while a loop runs.
    def site(self, stage, middle, body, start, args):
        locals_, _, state = start.args
        site = self.sites.setdefault(stage, {"rest": middle, "body": body, "state": state, "seen": []})
        if state != site["state"] or self.frame and args[:len(self.names)] != tuple(map(var, self.names)):
            raise Unsupported("a loop that starts with another frame")
        text = text_of(self.book, local="User.")
        if (rests(middle, text.show), body) != (rests(site["rest"], text.show), site["body"]):
            raise Unsupported("a loop that leaves other code to its caller each time")
        found, rest = {}, locals_
        while rest.name == ".Wasm_3a_SetAt":
            found.setdefault(rest.args[0].args[0], rest.args[1])
            rest = rest.args[2]
        entry = rest != var("ls")
        cursors = dict(zip(self.cursors_of(stage), args[len(self.names):]))
        if (found, cursors) in site["seen"]:
            return
        before = {i: self.slot_pattern(stage, i) for i in self.needed.get(stage, ())}
        if not entry:
            # Entry paths can leave different scratch locals unset. Carry only
            # locals known on every path. slot_pattern still rejects a read
            # of an unset local when the proof of a later round needs it.
            common = set.intersection(*(set(state) for state, _ in site["seen"]))
            for index in common - found.keys():
                found[index] = self.slot_pattern(stage, index)
        site["seen"].append((found, cursors))
        if any(self.slot_pattern(stage, i) != t for i, t in before.items()):
            raise Restart

    def slot_pattern(self, stage, index):
        seen = self.sites[stage]["seen"]
        if any(index not in found for found, _ in seen):
            raise Unsupported(f"a loop reads local {index}, which its caller does not set")
        # Two paths can start the loop in the same state.
        states = []
        for found, cursors in seen:
            if (found[index], cursors) not in states:
                states.append((found[index], cursors))
        values, maps = [v for v, _ in states], [c for _, c in states]

        def join(values, depth=0):
            if len(values) > 1 or depth < 2:
                for c in maps[0]:
                    if all(m[c] == v for m, v in zip(maps, values)):
                        return var(c)
            if all(v == values[0] for v in values):
                first = values[0]
                if len(values) > 1 or depth > 0 or not first.args or first.name not in (".Wasm_3a_Full32", ".Wasm_3a_Long"):
                    return first
            if any(v.name != values[0].name or len(v.args) != len(values[0].args) or not v.args for v in values):
                raise Unsupported(f"a loop changes local {index} in an unknown way")
            return Term(values[0].name, tuple(join([v.args[i] for v in values], depth + 1) for i in range(len(values[0].args))))
        return join(values)

    def slot(self, stage, index):
        """The place of a local among those that a loop is known to keep."""
        needed = self.needed.setdefault(stage, [])
        if index not in needed:
            needed.append(index)
        return needed.index(index)

    def fits(self, stage, locals_, args=None):
        args = args or [*self.names, *self.pointers, *self.cursors_of(stage)]
        return f"Fits{stage}({', '.join([*args, locals_])})"

    def machine(self, pointers, arity, framed=False):
        """Bind the emitted code, whose calls may each have a stack frame."""
        self.pointers = pointers
        self.arity = arity
        self.code = self.book.quote(self.book.invoke("Target_3a_code", ()))
        self.recursion = self.book.quote(self.book.invoke("Target_3a_recursion", ()))
        if framed:
            self.frame = self.normal(Term("Wasm_3a_frame__size", (self.code,)))
            self.lemmas = "Fr"
            run = self.normal(Term("Wasm_3a_apart__run", (var("code"), var("flow"), var("m"), Term("#", (1,)), self.frame)))
            self.book.framed = run.name
        self.locals = self.plain(self.book.quote(self.book.invoke("Target_3a_inputs", tuple(map(var, [*self.names, *pointers])))))
        slots, rest = [], self.locals
        while rest.name == ".Wasm_3a_SetAt":
            slots.append(rest.args[:2])
            rest = rest.args[2]
        for index, slot in sorted(slots, key=lambda s: -s[0].args[0]):
            rest = Term(".Wasm_3a_SetAt", (index, slot, rest))
        self.nested_locals = rest
        self.passed = [*self.names, *pointers]
        # Loops of the callees that the code links keep their own bound.
        self.rounds = var("all") if self.loops else Term("#", (1,))
        child = Term(".Wasm_3a_Loop", (Term("Wasm_3a_apart__marker"), var("kc"))) if framed else var("kc")
        # The last arguments of a run: this bound and the frame, or the
        # allowance for frames below a caller with a limit for each loop.
        self.limit = f"{self.within}n" if self.within is not None else "all" if self.loops else "1n"
        if self.frame:
            self.limit += f",{self.frame.args[0]}n"
        self.linked = self.normal(Term("Wasm_3a_relink__as", (
            self.code, self.recursion, Term("#", (arity,)), child, self.rounds)))

    def run(self, code, locals_, state=None):
        args = code, self.started(locals_, state), var("m")
        if self.within is not None:
            return Term("Wasm_3a_looped__within", (*args, Term("#", (self.within,))))
        if self.frame:
            return Term("Wasm_3a_apart__run", (*args, self.rounds, self.frame))
        return Term("Wasm_3a_limited", (*args, self.rounds))

    def runs(self, code, flow):
        """The text of a run, in the way that fits the query and its caller."""
        kind = "apart_run" if self.frame else "limited" if self.within is None else "looped_within"
        return f"W.{kind}({code},{flow},m,{self.limit})"

    def started(self, locals_, state=None):
        plain = Term(".Wasm_3a_Plain", (Term(".Wasm_3a_Saved"),))
        return Term(".Wasm_3a_Run", (locals_, Term(".Wasm_3a_EmptyStack"), state or plain))

    def starts(self, stage, locals_):
        """The text of a loop's start, with the frame that its query opened."""
        return f"loop{stage}_started({', '.join([*self.passed, locals_])})" if self.frame else f"started({locals_})"

    def machine_arguments(self, run):
        found = {}
        if not same(self.started(self.nested_locals), run.args[1], found):
            raise Unsupported("a nested call starts from other locals: " + run.args[1].brief()[:600])
        for pointer in self.pointers:
            if found.setdefault(pointer, var(pointer)) != var(pointer):
                raise Unsupported("a nested call passes another record")
        return tuple(found[n] for n in self.names)

    def is_flow(self, term):
        return term.name.startswith(RUN) or term.name in (
            "Wasm_3a_leave", "Wasm_3a_restore", "Wasm_3a_resume", "Wasm_3a_finish", "Wasm_3a_give__back")

    def fact(self, kind, key, text, search):
        show = text.show
        more = list(self.more)
        if kind == "Told":
            return call("Told", "kc", *more, "k", *map(show, key), *self.pointers, "m")
        stage, visits, args = key[:3]
        if kind == "Kept":
            if stage == self.loops:
                return call("Kept", "k", *more, show(search.policy), *map(show, args))
            fuel = "1n+k"
            return call(f"Kept{stage}", fuel, show(visits), *more, show(search.policy), *map(show, args))
        here = [*map(show, args[:len(self.names)]), *self.pointers, *map(show, args[len(self.names):])]
        return call(f"Round{stage}", "kc", *more, "k", show(visits), *here, show(key[3]), "m")


def ordered(term):
    """The parts of a term in the order of the program."""
    yield term
    if term.name != "#":
        for child in term.args:
            yield from ordered(child)


def joined(term):
    """A 64-bit union has two names, which are equal by computation."""
    return rebuilt(term, lambda t: Term("Bits_3a_disjoin", t.args)
                   if t.name == "Bits_3a_word__or" and t.args[0] == Term("#", (64,)) else t)


def substitute(term, values):
    return rebuilt(term, lambda t: values.get(t.name[1:], t) if t.name.startswith("$") else t)


def binders(params):
    return ", ".join(f"+{n}: {t}" for n, t in params.items())


def listed(*parts):
    """Join the parts of an argument list that are not empty."""
    return ", ".join(p for part in parts for p in ([part] if isinstance(part, str) else part) if p)


def source(plan, policy_checks, tree="C.tree()"):
    """The query as a recursive function, and its agreement with both captures.

    For another tree than the captured one there is no model to agree with.
    """
    # The search for these finds the typed values of the loops.
    checked = [kinds(plan, *check) for check in policy_checks]
    show = text_of(plan.book).show
    loops, more = plan.loops, list(plan.more)
    vs, ls = plan.values_, plan.locals_
    formal = [f"+{x}: S.Value" for x in [*ls, *vs]]
    here = [*ls, *vs]
    stages = range(loops + 1)
    grow = [f"+{n}: {t}" for n, t in plan.more.items()]

    def walk(n, stage, visits, policy, values):
        return call("walk", *([n, f"{stage}n", visits, *more] if loops else [n]), policy, *values)

    def shown(stage, i, policy, n="k"):
        """A call of a stage, as text."""
        j, visits, locals_, values = plan.called(stage, i)
        fix = lambda t: re.sub(r"\bp\b", policy, show(t))
        values = [fix(v) for v in [*locals_, *values]]
        return j, show(visits), values, walk(n if j == loops else f"1n+{n}", j, show(visits), policy, values)

    count = [len(plan.calls[s]) for s in stages]
    out = []
    if loops:
        out.append(f"""# The captured body, with one number of rounds for all its loops.
def body(+all: Nat) -> G.Expr:
  {show(plan.body)}

def tree(+n: Nat, +all: Nat) -> G.Expr:
  G.descend(n,0n,body(all))
""")
        for j, w in enumerate(plan.shapes):
            out.append(f"""def loop{j}(f: Nat, +n: Nat, +all: Nat) -> G.Expr:
  G.plug({show(Term(w.name, (var("f"), *w.args[1:])))},0n,tree(n,all))
""")
    else:
        out.append(f"""def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{{G.{"LimitedRows" if plan.last is None else "Limited"}{{_,_,x}}}}: x
    case _: G.Abort{{}}

def tree(n: Nat) -> G.Expr:
  G.descend(n,0n,strip({tree}))
""")
    run = f"G.execute(tree({listed('n', more)}),{show(plan.bound(map(var, vs), var('e')))},p)"
    out.append(f"""# The captured tree with a number of nested calls.
def source({listed("+n: Nat", grow, "+p: S.Policy", formal[len(ls):], "+e: G.Env")}) -> S.Value:
  {show(plan.entered(var("run"), map(var, vs))).replace("run", run)}
""")
    for s in stages:
        names = [f"+c{i}: S.Value" for i in range(count[s])]
        out.append(f"""# One level of the query, given the values of its calls.
def turn{s}({listed("+p: S.Policy", formal, names)}) -> S.Value:
  {show(plan.turn(s))}
""")
    turn = lambda s, policy, calls: call(f"turn{s}", policy, *here, *calls)
    fault = show(plan.entered(Term(".Semantics_3a_Fault"), map(var, vs)))
    level = lambda s: turn(s, "p", [shown(s, i, "p")[3] for i in range(count[s])])
    if loops:
        cases = f"    case 0n _ _: {fault}\n"
        for s in range(loops):
            cases += f"    case 1n+ +k {s}n 0n: S.Fault{{}}\n    case 1n+ +k {s}n 1n+ +f: {level(s)}\n"
        cases += f"    case 1n+ +k {loops}n _: {level(loops)}\n    case 1n+_ _ _: S.Fault{{}}\n"
        out.append(f"def walk({listed('n: Nat, stage: Nat, visits: Nat', grow, '+p: S.Policy', formal)}) -> S.Value:\n"
                   f"  match n stage visits:\n{cases}")
    else:
        out.append(f"def walk({listed('n: Nat, +p: S.Policy', formal)}) -> S.Value:\n"
                   f"  match n:\n    case 0n: {fault}\n    case 1n+ +k: {level(0)}\n")

    def rewrites(s, left, policy, step):
        """Replace the calls of a level by the walks that they equal."""
        text = ""
        walks = [shown(s, i, policy)[3] for i in range(count[s])]
        for i in range(count[s]):
            done = [step(s, j)[0] for j in range(i)]
            text += (f"      %{step(s, i)[1]} : "
                     f"{{{left} == {turn(s, policy, [*done, '_', *walks[i + 1:]])} : S.Value}}\n")
        return text + "      {==}\n"

    # The captured tree.
    lookups = {j: [f"G.lookup(e,{s.args[0]}n)" if s in plan.reach[j] else f"l{s.args[0]}" for s in plan.local_slots]
               + [f"G.lookup(e,{s.args[0]}n)" for s in plan.slots] for j in range(loops)}

    def scoped(s, text):
        """A loop has its values in the scope, not in its parameters."""
        if s < loops:
            for name, value in zip(here, lookups[s]):
                text = re.sub(rf"\b{name}\b", value, text)
        return text

    def captured(s, i):
        j, visits, values, _ = shown(s, i, "p")
        env = show(plan.scopes[s][i])
        if j == loops:
            args = values[len(ls):]
            left = call("source", "k", *more, "p", *args, env)
            proof = call("captured", *(["k", "0n", "0n"] if loops else ["k"]), *more, "p", *(["S.Fault{}"] * len(ls)), *args, env)
        else:
            left = f"G.execute(loop{j}({visits},k,all),{env},p)"
            proof = call("captured", "k", f"{j + 1}n", visits, "all", "p", *values, env)
        return scoped(s, left), scoped(s, proof)

    if loops:
        kinds_ = f"    case 0n: {{{call('source', 'n', 'all', 'p', *vs, 'e')} == {walk('n', loops, '0n', 'p', ['S.Fault{}'] * len(ls) + vs)} : S.Value}}\n"
        for j in range(loops):
            kinds_ += f"    case {j + 1}n: {{G.execute(loop{j}(f,n,all),e,p) == {walk('1n+n', j, 'f', 'p', lookups[j])} : S.Value}}\n"
        params = listed("+all: Nat, +p: S.Policy", formal, "+e: G.Env")
        body = ""
        for s in [loops, *range(loops)]:
            at = 0 if s == loops else s + 1
            if s == loops:
                body += f"    case 0n 0n _: {{==}}\n    case 1n+ +k 0n _:\n"
                left = call("source", "1n+k", "all", "p", *vs, "e")
                body += rewrites(s, left, "p", captured).replace("turn" + str(s) + "(p, " + ", ".join(here), "turn" + str(s) + "(p, " + ", ".join(["S.Fault{}"] * len(ls) + vs))
            else:
                body += f"    case +k {at}n 0n: {{==}}\n    case +k {at}n 1n+ +f:\n"
                text = rewrites(s, "LEFT", "p", captured)
                body += scoped(s, text).replace("LEFT", f"G.execute(loop{s}(1n+f,k,all),e,p)")
        out.append(f"""# What the scopes of the captured tree mean at each stage. Names that a
# level binds do not reach the nested calls.
def Captured({listed("+n: Nat, stage: Nat, +f: Nat", params)}) -> Data:
  match stage:
{kinds_}    case _: {{0n == 0n : Nat}}

def captured({listed("n: Nat, stage: Nat, f: Nat", params)}) -> {call("Captured", "n", "stage", "f", "all", "p", *here, "e")}:
  match n stage f:
{body}    case _ {beyond(plan)} _: {{==}}
""")
    else:
        out.append(f"""# Names that a level binds do not reach the nested calls.
def captured({listed("n: Nat, +p: S.Policy", formal, "+e: G.Env")}) -> {{{call("source", "n", "p", *vs, "e")} == {walk("n", 0, "", "p", vs)} : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+ +k:
{rewrites(0, call("source", "1n+k", "p", *vs, "e"), "p", captured)}""")

    # The model, which counts the rounds of its loops itself.
    model = plan.model
    if loops:
        root, field = plan.walks[0].args[:2]
        everything = f"S.visits(S.member({vs[plan.slots.index(root)]},{show(field)}))"

    def modelled(s, i):
        j, visits, values, _ = shown(s, i, "S.Exact{}")
        if not loops:
            return call(f"M.{model}", "k", *values), call("modelled", "k", *values)
        args = ["k" if j == loops else "1n+k", f"{j}n", visits]
        return tuple(call(f, *args, *given).replace("all", everything)
                     for f, given in ((f"M.{model}", plan.model_values(j, values)), ("modelled", values)))

    if tree != "C.tree()":
        pass
    elif loops:
        cases = ""
        for s in stages:
            if s < loops:
                cases += f"    case 0n {s}n _: {{==}}\n    case 1n+ +k {s}n 0n: {{==}}\n    case 1n+ +k {s}n 1n+ +f:\n"
            else:
                cases += f"    case 0n _ _: {{==}}\n    case 1n+ +k {s}n _:\n"
            at = (f"{s}n", "1n+f") if s < loops else (f"{loops}n", "0n")
            left = call(f"M.{model}", "1n+k", *at, *plan.model_values(s, here))
            cases += re.sub(r"\ball\b", everything, rewrites(s, left, "S.Exact{}", modelled))
        given = here
        if not plan.same_names:
            # Two locals can share a number in the model, each in its own loop.
            given = [f"number{i}({', '.join(['stage', *ls])})" for i in range(len(plan.model_locals[loops]))] + vs
            for i in range(len(plan.model_locals[loops])):
                rows_ = "".join(f"    case {j}n: {plan.model_locals[j][i]}\n" for j in range(loops) if plan.model_locals[j][i])
                out.append(f"""def number{i}({listed("stage: Nat", [f"{x}: S.Value" for x in ls])}) -> S.Value:
  match stage:
{rows_}    case _: S.Fault{{}}
""")
        out.append(f"""def modelled({listed("n: Nat, stage: Nat, f: Nat", formal)}) ->
  {{{call(f"M.{model}", "n", "stage", "f", *given)} == {call("walk", "n", "stage", "f", everything, "S.Exact{}", *here)} : S.Value}}:
  match n stage f:
{cases}    case 1n+_ {beyond(plan)} _: {{==}}
""")
    else:
        out.append(f"""def modelled({listed("n: Nat", formal)}) -> {{{call(f"M.{model}", "n", *vs)} == {walk("n", 0, "", "S.Exact{}", vs)} : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+ +k:
{rewrites(0, call(f"M.{model}", "1n+k", *vs), "S.Exact{}", modelled)}""")

    # Its typed values, and the replies of its calls.
    ps = binders(plan.types)
    policy = "+p: S.Policy"
    entry = typed(plan, loops, "n", "0n", "p", show)
    names = ", ".join(plan.names)
    out.append(f"""# A nested call faults or has an answer.
def reply({listed("+n: Nat", grow, policy, ps)}) -> Maybe<&2,{plan.answer}>:
  {plan.read_answer}({entry})

def Kept({listed("+n: Nat", grow, policy, ps)}) -> Data:
  {{Rec.of(Rec.{plan.wrap}({call("reply", "n", *more, "p", names)})) == {entry} : S.Value}}
""")
    for i, name in enumerate(vs if loops or plan.reduced else ()):
        if plan.inputs[i].args[0].name != ".Semantics_3a_Word":
            continue
        values = [show(v) for v in plan.inputs]
        later = vs[i + 1:]
        values[i:] = ["S.Fault{}", *later]
        out.append(f"""def missed{i}({listed("n: Nat", grow, policy, ps, [f"+{v}: S.Value" for v in later])}) -> {{S.Fault{{}} == {walk("n", loops, "0n", "p", ["S.Fault{}"] * len(ls) + values)} : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+_: {{==}}
""")
    for j in range(loops):
        state = binders({**plan.types, **{c: "Nat" for c in plan.cursors_of(j)}})
        value = typed(plan, j, "n", "f", "p", show)
        out.append(f"""def reply{j}({listed("+n: Nat, +f: Nat", grow, policy, state)}) -> Maybe<&2,{plan.answer}>:
  {plan.read_answer}({value})

def Kept{j}({listed("+n: Nat, +f: Nat", grow, policy, state)}) -> Data:
  {{Rec.of(Rec.{plan.wrap}({call(f"reply{j}", "n", "f", *more, "p", *plan.scope(j))})) == {value} : S.Value}}
""")
    return "\n".join([*out, *checked])


def beyond(plan):
    """A pattern for the numbers that are not a stage."""
    return "1n+" * (plan.loops + 1) + "_"


def typed(plan, stage, n, visits, policy, show, args=None):
    """A stage of the query on typed values, as text."""
    locals_, values = plan.state(stage, args)
    head = [n, f"{stage}n", visits, "all"] if plan.loops else [n]
    return call("walk", *head, policy, *map(show, [*locals_, *values]))


def kinds(plan, name, policy, extra):
    """Every answer of the query has the kind that the model reads."""
    out, cases = [], {}
    loops, more = plan.loops, plan.more
    # A search meets the loops of its stage, so those stages come later.
    order = range(loops, -1, -1)
    for stage in order:
        explored(plan, stage, policy, extra)
    cursors = [c for c in plan.cursors if any(c in plan.cursors_of(j) for j in range(loops))]
    keys = [*more, *extra, *plan.names]
    header = binders({**more, **extra, **plan.types})
    whole = binders({**more, **extra, **plan.types, **{c: "Nat" for c in cursors}})
    plain = text_of(plan.book).show

    def ih(key, show):
        stage, visits, args = key
        visits = show(visits) if loops else ""
        args = list(map(show, args))
        n = "k" if stage == loops else "1n+k"
        at = [n, f"{stage}n", visits] if loops else [n]
        full = [*more, *extra, *args[:len(plan.names)], *filled(plan, stage, cursors, args)]
        return (f"Rec.kept_{plan.kind}({typed(plan, stage, n, visits, show(policy), show, key[2])},"
                f"{call(name + '_has', *at, *full)})")

    for stage in order:
        state = {c: "Nat" for c in plan.cursors_of(stage)}
        params = {"k": "Nat", **({"f": "Nat"} if stage < loops else {}), **more, **extra, **plan.types, **state}
        check = Search(plan, params, f"{name}{stage}_kind" if loops else f"{name}_kind", "Bool")
        check.policy = policy
        level = plan.level(stage, var("k"), var("f"), policy, *plan.state(stage))
        goal = Term(f"Recursion_3a_is__{plan.kind}", (level,))
        proof = check.prove(check.simplify(goal), Term(".True"))
        facts = check.facts()
        plan.asks[stage] = list(check.kept.found)
        hyps = [ih(key, check.text.show) for _, key in check.kept.items()]
        out += [*check.text.definitions, *check.helpers]
        this = typed(plan, stage, "1n+k", "1n+f" if stage < loops else "0n", plain(policy), plain)
        out.append(f"""def {name}{stage}_level({", ".join(check.binders(params, facts))}) ->
  Rec.Yes(Rec.is_{plan.kind}({this})):
  {proof}
""")
        used = call(f"{name}{stage}_level", *params, *hyps)
        if not loops:
            cases[stage] = f"    case 0n: {{==}}\n    case 1n+ +k: {used}\n"
        elif stage < loops:
            cases[stage] = f"    case 0n {stage}n _: {{==}}\n    case 1n+ +k {stage}n 0n: {{==}}\n    case 1n+ +k {stage}n 1n+ +f: {used}\n"
        else:
            cases[stage] = f"    case 0n {stage}n _: {{==}}\n    case 1n+ +k {stage}n _: {used}\n    case _ {beyond(plan)} _: {{==}}\n"
    cases = "".join(cases[s] for s in sorted(cases))
    here = plan.names
    if loops:
        choices = "".join(f"    case {j}n: {typed(plan, j, 'n', 'f', plain(policy), plain)}\n" for j in range(loops))
        out.append(f"""def {name}_stage({listed("+n: Nat, stage: Nat, +f: Nat", whole)}) -> S.Value:
  match stage:
{choices}    case {loops}n: {typed(plan, loops, "n", "0n", plain(policy), plain)}
    case _: S.Fault{{}}

def {name}_has({listed("n: Nat, stage: Nat, f: Nat", whole)}) -> Rec.Yes(Rec.is_{plan.kind}({call(name + "_stage", "n", "stage", "f", *keys, *cursors)})):
  match n stage f:
{cases}""")
    else:
        out.append(f"""def {name}_has(n: Nat, {header}) -> Rec.Yes(Rec.is_{plan.kind}({typed(plan, 0, "n", "", plain(policy), plain)})):
  match n:
{cases}""")
    at = ["n", f"{loops}n", "0n"] if loops else ["n"]
    out.append(f"""def {name}(+n: Nat, {header}) -> {call("Kept", "n", *more, plain(policy), *here)}:
  Rec.kept_{plan.kind}({typed(plan, loops, "n", "0n", plain(policy), plain)},{call(name + "_has", *at, *keys, *filled(plan, loops, cursors, here))})
""")
    for j in range(loops):
        scope = plan.scope(j)
        state = binders({**more, **extra, **plan.types, **{c: "Nat" for c in plan.cursors_of(j)}})
        out.append(f"""def {name}{j}(+n: Nat, +f: Nat, {state}) -> {call(f"Kept{j}", "n", "f", *more, plain(policy), *scope)}:
  Rec.kept_{plan.kind}({typed(plan, j, "n", "f", plain(policy), plain)},{call(name + "_has", "n", f"{j}n", "f", *keys, *filled(plan, j, cursors, scope))})
""")
    return "\n\n".join(out)


def explored(plan, stage, policy, extra):
    """Find the typed values of the loops that a stage reaches."""
    params = {"k": "Nat", "f": "Nat", **plan.more, **extra, **plan.types, **{c: "Nat" for c in plan.cursors}}
    check = Search(plan, params, "found", "Bool")
    check.policy = policy
    level = plan.level(stage, var("k"), var("f"), policy, *plan.state(stage))
    check.prove(check.simplify(Term(f"Recursion_3a_is__{plan.kind}", (level,))), Term(".True"))


def filled(plan, stage, cursors, args):
    """The cursors of a stage, with a zero for those of other stages."""
    known = dict(zip(plan.cursors_of(stage), args[len(plan.names):])) if stage < plan.loops else {}
    return [known.get(c, "0n") for c in cursors]


def execution(plan):
    """The emitted code of each stage, for the entry and for a nested call."""
    out = []
    loops, more = plan.loops, plan.more
    pointers = {p: "Nat" for p in plan.pointers}
    base = {"kc": "W.Code", **more, "k": "Nat"}
    here = list(plan.types)
    inputs = ", ".join(plan.passed)
    formal = binders({**plan.types, **pointers})
    plain = text_of(plan.book, local="User.").show
    rounds = plain(plan.rounds)
    started = f"{'entry_inputs' if plan.reduced else 'T.inputs'}({inputs})"
    grow = [f"+{n}: {t}" for n, t in more.items()]
    rounds_left = lambda j, n: (f"{plan.lemmas}.carry(loop{j}_rest(kc,all,{inputs}),"
                                f"{plan.runs(f'W.unroll({n},loop{j}_body(kc,all))', plan.starts(j, 'ls'))},m,{plan.limit})")
    walk = lambda stage, n, f: "User." + typed(plan, stage, n, f, "S.Modulo{m}", plain)
    known = lambda search: lambda walk, stage, args: (
        call("User.replied", "k", *more, "m", *map(search.text.show, args)) if stage == loops else
        call(f"User.replied{stage}", "1n+k", search.text.show(walk.args[2]), *more, "m", *map(search.text.show, args)))
    searches = {}

    def search_level(name, params, left, right, loop=None):
        search = Search(plan, params, name, local="User.")
        search.policy = plan.modulo
        search.known = known(search)
        search.loop = loop
        proof = search.prove(search.simplify(left), search.simplify(right))
        searches[name] = search
        return search, proof

    levels = []
    for name, observe, locals_, text in (
            ("inner", "CallResult_3a_exact", plan.nested_locals, f"nested_inputs({inputs})"),
            ("outer", "Wasm_3a_observe", plan.locals, started))[:1 if plan.within is not None else 2]:
        params = {**base, **plan.types, **pointers, "m": "Nat"}
        search, proof = search_level(name, params, Term(observe, (plan.run(plan.linked, locals_),)),
                                     plan.level(loops, var("k"), None, plan.modulo, *plan.state(loops)))
        fn = "Out.exact" if name == "inner" else "W.observe"
        levels += [*search.text.definitions, *search.helpers, f"""def {name}_level({", ".join(search.binders(params, search.facts()))}) ->
  {{{fn}({plan.runs(f"linked({listed('kc', more)})", f"started({text})")}) == {walk(loops, "1n+k", "0n")} : S.Value}}:
  {proof}
"""]
    # A loop can need more of its locals to show what it keeps of them.
    fitting = {}
    for j in range(loops - 1, -1, -1):
        cursors = plan.cursors_of(j)
        params = {**base, "f": "Nat", **plan.types, **pointers, **{c: "Nat" for c in cursors}, "ls": "W.Locals", "m": "Nat"}
        site = plan.sites[j]
        flow = plan.run(Term("Wasm_3a_unroll", (Term(".Succ", (var("f"),)), site["body"])), var("ls"), site["state"])
        for block in reversed(site["rest"]):
            at = next(i for i, x in enumerate(block.args) if plan.is_flow(x))
            flow = Term(block.name, (*block.args[:at], flow, *block.args[at + 1:]))
        level = plan.level(j, var("k"), var("f"), plan.modulo, *plan.state(j))
        search, proof = search_level(f"loop{j}", params, Term("CallResult_3a_exact", (flow,)), level, j)
        state = ", ".join([*here, *plan.pointers, *cursors])
        levels += [*search.text.definitions, *search.helpers, f"""def loop{j}_level({", ".join(search.binders(params, search.facts()))}) ->
  {call(f"Round{j}", "kc", *more, "k", "1n+f", state, "ls", "m")}:
  %Equal.sym(S.Value,{plain(plan.reply_value(plan.walk(var("1n+k"), j, var("1n+f"), plan.modulo, *plan.state(j)), j, tuple(map(var, plan.scope(j)))))},{walk(j, "1n+k", "1n+f")},
    User.replied{j}(1n+k,1n+f,{", ".join([*more, "m", *here, *cursors])})) :
    {{Out.exact({rounds_left(j, "1n+f")}) == _ : S.Value}}
  {proof}
"""]

    union = [c for c in plan.cursors if any(c in plan.cursors_of(j) for j in range(loops))]
    cursors_ = binders({c: "Nat" for c in union})

    def claims(name, n, loop=None):
        """The facts of a level, each from an earlier step of the induction."""
        search, text = searches[name], []
        show = search.text.show
        for args in search.told.found:
            if loops:
                text.append(call("nested", n, "0n", "0n", *more, *map(show, args), *plan.pointers, *["0n"] * len(union), "W.BaseLocals{}", "m", "{==}"))
            else:
                text.append(call("nested", n, *map(show, args), *plan.pointers, "m"))
        for i, (j, visits, args, locals_) in enumerate(search.rounds.found):
            fits = fitted(name, i, j, args, locals_, loop)
            args = list(map(show, args))
            text.append(call("nested", n, f"{j + 1}n", show(visits), *more, *args[:len(here)], *plan.pointers,
                             *filled(plan, j, union, args), show(locals_), "m", fits))
        return text

    def fitted(name, i, j, args, locals_, loop):
        """The locals of the next round still hold what the loop reads."""
        if loop is None:
            return "{==}"
        params = {**plan.types, **pointers, **{c: "Nat" for c in plan.cursors_of(loop)}, "ls": "W.Locals"}
        search = Search(plan, params, f"{name}_fits{i}_", "W.Locals")
        search.loop = loop
        names = dict(zip(plan.scope(j), args))
        # The search can find more locals to keep.
        done = -1
        while done != len(plan.needed.setdefault(j, [])):
            done = len(plan.needed[j])
            left, right = Term(".Wasm_3a_BaseLocals"), Term("Wasm_3a_shared", (locals_,))
            for index in reversed(plan.needed[j]):
                at = Term("#", (index,))
                left = Term(".Wasm_3a_SetAt", (at, substitute(plan.slot_pattern(j, index), names), left))
                right = Term(".Wasm_3a_SetAt", (at, Term("Wasm_3a_get", (locals_, at)), right))
            proof = search.prove(search.simplify(left), search.simplify(right))
        show = search.text.show
        shown = list(map(show, args))
        fits.extend([*search.text.definitions, *search.helpers, f"""def {name}_fits{i}({", ".join(search.binders(params, search.facts()))}) ->
  {plan.fits(j, show(locals_), [*shown[:len(here)], *plan.pointers, *shown[len(here):]])}:
  {proof}
"""])
        return call(f"{name}_fits{i}", *params, "fits")

    fits = []
    inner = claims("inner", "k")
    outer = claims("outer", "n") if plan.within is None else []
    turns = {j: claims(f"loop{j}", "n", j) for j in range(loops)}
    # A list may have grown for a loop whose claims were already written.
    known_ = {j: len(x) for j, x in plan.needed.items()}
    fits.clear()
    turns = {j: claims(f"loop{j}", "n", j) for j in range(loops)}
    if known_ != {j: len(x) for j, x in plan.needed.items()}:
        raise Unsupported("the locals that a loop keeps do not settle")

    same = f"def entry_inputs({formal}) -> W.Locals:\n  {plain(plan.locals)}\n\n" if plan.reduced else ""
    head = f"""def linked({listed("+kc: W.Code", grow)}) -> W.Code:
  W.relink_as(T.code(),T.recursion(),{plan.arity}n,{"W.Loop{W.apart_marker(),kc}" if plan.frame else "kc"},{rounds})

def child({listed("n: Nat", grow)}) -> W.Code:
  W.{"descend_apart" if plan.frame else "descend_as"}(n,{rounds},T.recursion(),{plan.arity}n,T.code())

# The locals of a nested call. The entry binds the same ones in another order.
def nested_inputs({formal}) -> W.Locals:
  {plain(plan.nested_locals)}

{same}def started(+ls: W.Locals) -> W.Flow:
  W.Run{{ls,W.EmptyStack{{}},W.Plain{{W.Saved{{}}}}}}

def Told({listed("+kc: W.Code", grow, "+k: Nat", formal, "+m: Nat")}) -> Data:
  {{Out.exact({plan.runs("kc", f"started(nested_inputs({inputs}))")}) == Rec.of(Rec.{plan.wrap}({call("User.reply", "k", *more, "S.Modulo{m}", *here)})) : S.Value}}
"""
    out.append(head)
    for j in range(loops):
        cursors = plan.cursors_of(j)
        state = binders({**plan.types, **pointers, **{c: "Nat" for c in cursors}})
        site = plan.sites[j]
        rest = rests(site["rest"], plain)
        kept = lambda value, base: "".join(f"W.SetAt{{{i}n,{value(i)}," for i in plan.needed[j]) + base + "}" * len(plan.needed[j])
        opened = f"""def loop{j}_started({formal}, +ls: W.Locals) -> W.Flow:
  W.Run{{ls,W.EmptyStack{{}},{plain(site["state"])}}}

""" if plan.frame else ""
        out.append(f"""# The rounds of a loop, what its query does after them, and the locals
# that each round leaves the same.
def loop{j}_body(+kc: W.Code, +all: Nat) -> W.Code:
  {plain(site["body"])}

def loop{j}_rest(+kc: W.Code, +all: Nat, {formal}) -> List<&2,Rec.Rest>:
  [{",".join(rest)}]

{opened}def loop{j}_count() -> Nat:
  {len(plan.needed[j])}n

def loop{j}_values({state}) -> W.Locals:
  {kept(lambda i: plain(plan.slot_pattern(j, i)), "W.BaseLocals{}")}

def loop{j}_kept(+ls: W.Locals) -> W.Locals:
  {kept(lambda i: f"W.get(ls,{i}n)", "W.shared(ls)")}

def Fits{j}({state}, +ls: W.Locals) -> Data:
  {{loop{j}_values({", ".join([*plan.passed, *cursors])}) == loop{j}_kept(ls) : W.Locals}}

def Round{j}(+kc: W.Code, +all: Nat, +k: Nat, +f: Nat, {state}, +ls: W.Locals, +m: Nat) -> Data:
  {{Out.exact({rounds_left(j, "f")}) ==
    Rec.of(Rec.{plan.wrap}(User.reply{j}(1n+k,f,all,S.Modulo{{m}},{", ".join(plan.scope(j))}))) : S.Value}}
""")
    out += [*levels, *fits]
    entered = f"""      %Equal.sym(S.Value,Rec.of(Rec.{plan.wrap}({call("User.reply", "1n+k", *more, "S.Modulo{m}", *here)})),{walk(loops, "1n+k", "0n")},{call("User.replied", "1n+k", *more, "m", *here)}) :
        {{Out.exact({plan.runs(call("child", "1n+k", *more), f"started(nested_inputs({inputs}))")}) == _ : S.Value}}
      inner_level({", ".join([call("child", "k", *more), *more, "k", inputs, "m", *inner])})
"""
    if loops:
        state = [*plan.passed, *union]
        claim = fit = body = ""
        for j in range(loops):
            mine = [*plan.passed, *plan.cursors_of(j)]
            claim += f"    case {j + 1}n: {call(f'Round{j}', 'child(n,all)', 'all', 'n', 'f', *mine, 'ls', 'm')}\n"
            fit += f"    case {j + 1}n: {plan.fits(j, 'ls', mine)}\n"
            body += f"""    case +n {j + 1}n 0n: {{==}}
    case +n {j + 1}n 1n+ +f:
      {call(f"loop{j}_level", "child(n,all)", "all", "n", "f", *mine, "ls", "m", "fits", *turns[j])}
"""
        whole = listed("+all: Nat", formal, cursors_, "+ls: W.Locals")
        out.append(f"""def Claim(+n: Nat, stage: Nat, +f: Nat, {whole}, +m: Nat) -> Data:
  match stage:
    case 0n: Told(child(n,all),all,n,{inputs},m)
{claim}    case _: {{0n == 0n : Nat}}

def Fits(stage: Nat, {listed(formal, cursors_, "+ls: W.Locals")}) -> Data:
  match stage:
{fit}    case _: {{0n == 0n : Nat}}

# The call of a query comes before its loops, and a loop before those
# that start it.
def nested(n: Nat, stage: Nat, f: Nat, {whole}, +m: Nat, +fits: {call("Fits", "stage", *state, "ls")}) -> {call("Claim", "n", "stage", "f", "all", *state, "ls", "m")}:
  match n stage f:
    case 0n 0n _: {{==}}
    case 1n+ +k 0n _:
{entered}{body}    case _ {beyond(plan)} _: {{==}}
""")
    else:
        out.append(f"""def nested(n: Nat, {formal}, +m: Nat) -> Told(child(n),n,{inputs},m):
  match n:
    case 0n: {{==}}
    case 1n+ +k:
{entered}""")
    if plan.within is not None:
        return "\n\n".join(out)
    bound = f"  +all = Rec.more({plain(plan.visits)})\n" if loops else ""
    code = call("child", "n", *more)
    source_ = call("User.source", "1n+n", *more, "S.Modulo{m}", *map(plain, plan.inputs), "G.EmptyEnv{}")
    faults = ["S.Fault{}"] * len(plan.locals_)
    agreed = call("User.captured", "1n+n", *(["0n", "0n"] if loops else []), *more, "S.Modulo{m}", *faults, *map(plain, plan.inputs), "G.EmptyEnv{}")
    last = None
    copied = "".join(f"  +{p} = {p}\n" for p in [*plan.passed, "m"])
    head = f"def T.execution({inputs}, m):\n{copied}  +n = {plain(plan.budget)}\n{bound}"
    if plan.reduced:
        # The entry is one use of a theorem about numbers that are reduced.
        last = f"""{head}  entered({listed("n", more, plan.entry(plain), plan.pointers, "m")})
"""
        head = f"""def entered({listed("+n: Nat", grow, formal, "+m: Nat")}) ->
  {{W.observe({plan.runs(f"linked({listed(code, more)})", f"started({started})")}) == {source_} : S.Value}}:
"""
    if plan.last is not None:
        last = limited_execution(plan, inputs, formal, started, copied, source_, plain)
    out.append(f"""{head}  %Equal.sym(S.Value,{source_},{walk(loops, "1n+n", "0n")},
    {agreed}) :
    {{W.observe({plan.runs(f"linked({listed(code, more)})", f"started({started})")}) == _ : S.Value}}
  outer_level({", ".join([code, *more, "n", inputs, "m", *outer])})
""")
    out += [last] if last else []
    return "\n\n".join(out)


def calls_left(plan, value):
    """The number of calls of a query with a depth limit, which waits for a value."""
    return f"S.after_known({value},{plan.last + 2}n)"


def limited_execution(plan, inputs, formal, started, copied, source, plain):
    """The number of calls in the entry stands for a constant, on both sides."""
    names = plan.entry(plain)
    table = next((n for n, t in plan.types.items() if t.startswith("List<")), None)
    if table is None:
        raise Unsupported("expected a table beside a depth limit")
    counts = [calls_left(plan, f"S.rows({table})"), calls_left(plan, names[plan.names.index(plan.depth) - 1])]
    known = [f"Equal.sym(Nat,{c},{plan.last + 2}n,Lim.known({c[14:].rsplit(',', 1)[0]},{plan.last + 2}n))" for c in counts]
    visits = [f"Rec.more({plain(plan.visits)})"] if plan.loops else []
    rounds = "+all: Nat, " if plan.loops else ""
    run = lambda calls: f"W.observe({plan.runs(call('child', calls, *plan.more), f'started({started})')})"
    ends = lambda calls: source.replace("1n+n", calls, 1)
    return f"""def bounded(+n: Nat, +c: Nat, +d: Nat, {rounds}{formal}, +m: Nat, same_c: {{1n+n == c : Nat}}, same_d: {{1n+n == d : Nat}}) ->
  {{{run("c")} == {ends("d")} : S.Value}}:
  %same_c : {{{run("_")} == {ends("d")} : S.Value}}
  %same_d : {{{run("1n+n")} == {ends("_")} : S.Value}}
  entered({listed("n", plan.more, inputs, "m")})

def T.execution({inputs}, m):
{copied}  bounded({plan.last + 1}n,{",".join([*counts, *visits, *names, *plan.pointers, "m", *known])})
"""


def decided(plan, name, params, end, goal, facts, extra=(), local=""):
    """The goal about a level holds when these facts do."""
    plain = text_of(plan.book, local=local)
    plain.names = dict(plan.shown)
    out, show, more = [], plain.show, list(plan.more)
    search = Search(plan, params, f"{name}_", "Bool", local)
    search.policy = plan.exact
    search.total = True
    search.asked = [search.simplify(t) for t in extra]
    search.known = lambda walk, s, args: (
        call((local if walk.name == WALK else "") + ("answers" if s == plan.loops else f"answers{s}"), search.text.show(walk.args[0]),
             *([search.text.show(walk.args[2])] if s < plan.loops else []), *more, *map(search.text.show, args)))
    left = Term(".False")
    for fact, _ in reversed(facts):
        left = Term("Recursion_3a_unless", (Term("Bool.not", (fact,)), left))
    proof = search.prove(search.simplify(Term("Recursion_3a_unless", (goal, left))), Term(".True"))
    typed_ = ", ".join(search.binders(params, []))
    passed = ", ".join(params)
    out.extend([*search.text.definitions, *search.helpers])
    for i, (fact, _) in enumerate(facts):
        out.append(f"def {name}_fact{i}({typed_}) -> Bool:\n  {show(fact)}")
    out.append(f"def {name}_rest{len(facts)}({typed_}) -> Bool:\n  False{{}}")
    for i in reversed(range(len(facts))):
        out.append(f"def {name}_rest{i}({typed_}) -> Bool:\n  Rec.unless(Bool.not({name}_fact{i}({passed})),{name}_rest{i + 1}({passed}))")
    chain = proof
    for i in range(len(facts)):
        chain = (f"Rec.trust({end},{name}_fact{i}({passed}),{name}_rest{i + 1}({passed}),fact{i},\n    {chain})")
    listed_ = ", ".join(f"+fact{i}: Rec.Yes({name}_fact{i}({passed}))" for i in range(len(facts)))
    out.append(f"""def {name}_level({typed_}, {listed_}) -> Rec.Yes({end}):
  Rec.settled({end},{chain})
""")
    return out


def marked(plan):
    """The limit and the marks of a query that marks the rows on its path."""
    if plan.loops != 1 or len(plan.cursors_of(0)) != 1:
        raise Unsupported("expected one loop that marks its rows")
    cursor = var(plan.cursors_of(0)[0])
    parts = set(terms(plan.normal(plan.level(0, var("k"), var("f"), plan.exact, *plan.state(0)))))
    both = Term(".Semantics_3a_BitAnd", (Term("#", (64,)),))
    marks = {t.args[2] for t in parts if t.name == "Semantics_3a_right" and t.args[0] == both and cursor in terms(t.args[3])}
    limits = {t.args[1] for t in parts if t.name == "Signed_3a_compare" and t.args[0] == cursor}
    if len(marks) != 1 or len(limits) != 1 or not marks | limits <= set(map(var, plan.names)):
        raise Unsupported("expected a loop below one argument, with its marks in another")
    return *limits, *marks


def marked_totality(plan, entry, supplied_laws, limit, seen):
    """Each nested call marks a row that was free, see src/Marks.bend."""
    show = text_of(plan.book).show
    names = plan.names
    cursor = plan.cursors_of(0)[0]
    place = [names.index(t.name[1:]) for t in (limit, seen)]
    limit, seen, rows = show(limit), show(seen), show(plan.budget)
    formal = binders(plan.types)
    zero, succ = Term("#", (0,)), Term(".Succ", (var("n1"),))
    here = ", ".join(names)
    walk = lambda stage, n, f, args=None: typed(plan, stage, n, f, "S.Exact{}", show, args)
    spare = lambda n: f"Rec.within(1n+Marks.free({limit},64n,{seen}),{n})"
    turn = lambda n, f, i, g: f"Marks.Round({g},{f},{i},{limit},{rows},{spare(n)})"
    goal = lambda *key: f"Rec.answered({walk(*key)})"
    at = lambda i: tuple(map(var, names)) + (i,)
    entered = lambda n: f"Marks.Entry({goal(1, n, '0n')},{n},{limit},{rows},{seen})"

    params = {"n1": "Nat", "f": "Nat", "all": "Nat", **plan.types, cursor: "Nat"}
    known = f"{cursor},{limit},{rows},on,at"
    answered = lambda term: Term("Recursion_3a_answered", (term,))
    before = Term("Marks_3a_before", (var(cursor), var(limit)))
    implies = lambda a, b: Term("Recursion_3a_implies", (a, b))
    fact = lambda term, proof: (term, proof)
    index = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Word", (var(cursor),)),))
    facts = [
        (implies(before, Term("Nat.is__lt", (var(cursor), plan.budget))), f"Marks.row_there({known})"),
        (implies(before, Term("Semantics_3a_unsigned__fits", (Term("#", (6,)), index))), f"Marks.bit_there({known})"),
        (implies(before, Term("Semantics_3a_safe", (Term(".Semantics_3a_Plus"), Term("#", (63,)), var(cursor), Term("#", (1,))))),
         f"Marks.next_there({known})")]
    # The next round, and the nested calls, which mark the row.
    given = []
    for stage, visits, args in plan.asks[0]:
        shown = list(map(show, args))
        if stage == 0:
            step = plan.normal(Term("Marks_3a_next", (var(cursor),)))
            if args[:-1] != at(None)[:-1] or args[-1] != step or visits != var("f"):
                raise Unsupported("a loop over something else than each row")
            walked = plan.walk(succ, 0, visits, plan.exact, *plan.state(0, args))
            facts.append((implies(before, answered(walked)),
                          f"Marks.round_after({goal(0, '1n+n1', 'f', args)},f,{cursor},{limit},{rows},{spare('1n+n1')},on,at,left,ok,owed{len(given)})"))
            given.append((turn("1n+n1", "f", f"Marks.next({cursor})", goal(0, "1n+n1", "f", args)),
                          call("total", "1n+n1", "0n", "f", "all", *shown, "wide")))
            continue
        mark = plan.normal(Term("Bits_3a_disjoin", (Term("#", (64,)), var(seen), Term("Marks_3a_place", (Term("#", (64,)), var(cursor))))))
        if args[place[0]] != var(limit) or args[place[1]] != mark or plan.rows_of(args) != plan.budget:
            raise Unsupported("a nested call that does not mark the row of the loop")
        walked = plan.walk(var("n1"), 1, zero, plan.exact, *plan.state(1, args))
        clear = Term("Marks_3a_clear", (Term("#", (64,)), var(seen), Term("Marks_3a_place", (Term("#", (64,)), var(cursor)))))
        facts.append((implies(before, implies(clear, answered(walked))),
                      f"Marks.call_after({goal(1, 'n1', '0n', args)},n1,{known.split(',on')[0]},{seen},on,at,ok,owed{len(given)})"))
        given.append((f"Marks.Entry({goal(1, 'n1', '0n', args)},n1,{limit},{rows},{show(mark)})",
                      call("total", "n1", "1n", "0n", "all", *shown, "0n", "wide")))
    end = goal(0, "1n+n1", "1n+f")
    out = decided(plan, "total0", params, end, answered(plan.level(0, var("n1"), var("f"), plan.exact, *plan.state(0))), facts)
    typed_ = ", ".join(f"+{p}: {t}" for p, t in params.items())
    passed = ", ".join(params)
    owed = ", ".join(f"+owed{i}: Rec.Yes({p})" for i, (p, _) in enumerate(given))
    out.append(f"""def total0({typed_}, {owed}) -> Rec.Yes({turn("1n+n1", "1n+f", cursor, end)}):
  Marks.promised({end},1n+f,{cursor},{limit},{rows},{spare("1n+n1")},+on => +at => +left => +ok =>
    total0_level({passed}, {", ".join(proof for _, proof in facts)}))
""")

    # The call itself first tests its arguments. Its condition only speaks
    # of the table where those tests do not answer it.
    params = {"n1": "Nat", "all": "Nat", **plan.types}
    passed = ", ".join(params)
    typed_ = ", ".join(f"+{p}: {t}" for p, t in params.items())
    end, first = goal(1, "1n+n1", "0n"), goal(0, "1n+n1", "all", at(zero))
    level = answered(plan.level(1, var("n1"), None, plan.exact, *plan.state(1)))
    began = answered(plan.walk(succ, 0, var("all"), plan.exact, *plan.state(0, at(zero))))
    if [(s, v, a) for s, v, a in plan.asks[1]] != [(0, var("all"), at(zero))]:
        raise Unsupported("a query that does more than its loop")
    out += decided(plan, "total1", params, end, level, [(began, "")])
    room = Term("Marks_3a_room", (var(limit), plan.budget))
    condition = Term("Marks_3a_granted", (entry,))
    out += decided(plan, "start", params, end, level, [(condition, ""), (implies(room, began), "")])
    start = f"Marks.first_round({first},all,{limit},{rows},{spare('1n+n1')},on,wide,ok,owed)"
    owed = f"+wide: Rec.Yes(Rec.within(1n+{rows},all)), +owed: Rec.Yes({turn('1n+n1', 'all', '0n', first)})"
    out.append(f"""def total1({typed_}, {owed}) -> Rec.Yes({entered("1n+n1")}):
  Marks.allowed({end},1n+n1,{limit},{rows},{seen},+on => +ok => total1_level({passed}, {start}))
""")
    whole = f"{formal}, +{cursor}: Nat"
    rest = f"{here}, {cursor}"
    absurd = f"Marks.no_calls(Marks.room({limit},{rows}),Rec.within({cursor},{limit}),Rec.within(1n+{limit},Nat.add(f,{cursor})),{goal(0, '0n', 'f')})"
    out.append(f"""def owed(+n: Nat, stage: Nat, +f: Nat, +all: Nat, {whole}) -> Bool:
  match stage:
    case 0n: {turn("n", "f", cursor, goal(0, "n", "f"))}
    case 1n: {entered("n")}
    case _: True{{}}

def total(n: Nat, stage: Nat, f: Nat, +all: Nat, {whole}, +wide: Rec.Yes(Rec.within(1n+{rows},all))) -> Rec.Yes(owed(n,stage,f,all,{rest})):
  match n stage f:
    case 0n 0n +f: {absurd}
    case 0n 1n _: Marks.no_entry(Marks.room({limit},{rows}),{goal(1, "0n", "0n")})
    case 1n+ +n1 0n 0n: Marks.no_rounds({goal(0, "1n+n1", "0n")},{cursor},{limit},{rows},{spare("1n+n1")})
    case 1n+ +n1 0n 1n+ +f: total0(n1, f, all, {rest}, {", ".join(proof for _, proof in given)})
    case 1n+ +n1 1n _: total1(n1, all, {here}, wide, total(1n+n1, 0n, all, all, {here}, 0n, wide))
    case _ 1n+1n+_ _: {{==}}

def start({typed_}, {owed}, +enough: Rec.Yes(Rec.within(1n+{rows},1n+n1)), +allowed: Rec.Yes({show(condition)})) -> Rec.Yes({end}):
  start_level({passed}, allowed, Marks.when(Marks.room({limit},{rows}),{first},+on =>
    {start.replace(",wide,ok,", f",wide,Marks.begun({limit},{rows},{seen},1n+n1,on,enough),")}))
""")
    same_ = "Rec.within_same(1n+n)"
    if plan.within is not None:
        bounded = re.sub(r"\ball\b", f"1n+{rows}", typed(plan, 1, f"1n+{rows}", "0n", "S.Exact{}", show))
        out.append(f"""def allowed({formal}, +ok: Rec.Yes(Marks.granted({show(entry)}))) -> Rec.Yes(Rec.answered({bounded})):
  +n = {rows}
  +all = Rec.more(n)
  start(n, all, {here}, {same_},
    total(1n+n, 0n, all, all, {here}, 0n, {same_}), {same_}, ok)
""")
        return "\n\n".join(out)
    law = conclusion(plan, show, 1, supplied_laws, show(entry), f"""start(n, all, {here}, {same_},
      total(1n+n, 0n, all, all, {here}, 0n, {same_}), {same_},
      %Equal.sym(S.Value,{show(entry)},S.bit(True{{}}),ok) : Rec.Yes(Marks.granted(_)) {{==}})""")
    return "\n\n".join([*out, *law])


def items_of(items):
    """The items of a list."""
    return [items.args[0], *items_of(items.args[1])] if items.name == ".Con" else []


def conjuncts(entry):
    """The parts of an entry condition that have to hold together."""
    bit = lambda t: t.args[0].args[0] if t.name == ".Semantics_3a_Good" and t.args[0].name == ".Semantics_3a_Bit" else None
    parts = []
    while entry.name == "Semantics_3a_choose" and bit(entry.args[0]) and bit(entry.args[2]) == Term(".False"):
        parts.append(bit(entry.args[0]))
        entry = entry.args[1]
    return [*parts, bit(entry)] if bit(entry) else []


def totality(plan, entry, supplied_laws=False, own=None):
    """Every call that the entry condition allows has an answer.

    With `own`, the query that checks the conditions of its calls, the
    claim is that both have the same answer. The checks then all succeed.
    """
    if plan.marks:
        if own:
            raise Unsupported("a query that marks its rows and has call conditions needs a manual proof")
        return marked_totality(plan, entry, supplied_laws, *marked(plan))
    local = "User." if own else ""
    plain = text_of(plan.book, local=local)
    show = plain.show
    parts = conjuncts(entry)
    conditions = [c for c in parts if c.name in PATHS]
    # Tests of the arguments can follow, such as `id >= 0`.
    extra = parts[len(conditions):]
    if not conditions or conditions != parts[:len(conditions)]:
        raise Unsupported("expected one or more `ends` as the entry condition, and any other test after them")
    condition = conditions[0]
    # A condition on two tables counts the visits of a loop itself.
    tour = condition.name == "Semantics_3a_toured"
    if tour and (not plan.loops or len(conditions) > 1):
        raise Unsupported("expected one condition on two tables beside a loop")
    if tour:
        if condition.args[8] != Term(".True" if plan.last is not None else ".False"):
            raise Unsupported("expected visits for a query bounded by its depth and ends for one bounded by rows")
        rounds = Term(".Succ", (plan.visits,))
        if condition.args[5] != rounds:
            raise Unsupported("expected loops over the second table of the condition")
        condition = Term(condition.name, (*condition.args[:5], var("all"), *condition.args[6:]))
        conditions = [condition]
    # The depth itself only has to be a number without a sign. The proof
    # carries that along beside the condition.
    signed = None
    if plan.last is not None:
        if own:
            raise Unsupported("a query with a depth limit and call conditions needs a manual proof")
        signed = Term("Cmp.is__ge", (Term("Signed_3a_compare", (var(plan.depth), Term("#", (0,)))),))
        if not extra or extra[-1] != signed or len(conditions) > 1:
            shape = "visits" if tour else "ends"
            raise Unsupported(f"expected one `{shape}` and `signed>= 0` for the depth, which comes last, not {show(parts[-1])}")
        extra = extra[:-1]
    plan.conditions = conditions
    plan.extra = extra
    loops, more, names = plan.loops, plan.more, plan.names
    here = tuple(map(var, names))
    zero = Term("#", (0,))
    succ = lambda t: Term(".Succ", (t,))
    union = [c for c in plan.cursors if any(c in plan.cursors_of(j) for j in range(loops))]

    def allowed(n, args, condition=condition):
        budgets = (n, *condition.args[1:]) if tour else (condition.args[0], n, *condition.args[2:])
        return substitute(Term(condition.name, budgets), dict(zip(names, args)))

    # The loops go over rows of the table that the condition visits.
    rows = [n for n in names if plan.types[n] == "Nat" and n in variables(condition.args[PATHS[condition.name]])]
    if loops and (len(rows) != 1 or len(conditions) > 1):
        raise Unsupported("expected a condition on the rows from one argument")
    if not tour and any(c.args[0] != Term(".False") for c in conditions):
        raise Unsupported("expected a condition on complete paths")
    # Conditions on several arguments often allow the same steps.
    plan.shown = {}
    for c in conditions:
        plan.shown.setdefault(c.args[4 if tour else 3], f"routes{len(plan.shown) or ''}()")
    written = [f"def {name} -> List<&2,S.{'Hop' if tour else 'Route'}>:\n  {show(steps)}\n" for steps, name in plan.shown.items()]
    plain.names = dict(plan.shown)
    place = lambda args, c=condition: substitute(c.args[PATHS[c.name]], dict(zip(names, args)))
    implies = lambda a, b: Term("Recursion_3a_implies", (a, b))

    def heads(stage, args):
        """The row that each cursor of a loop is at."""
        found = []
        known = dict(zip(plan.scope(stage), args))
        turn = set(terms(plan.turn(stage)))
        for name, pattern in zip([*plan.locals_, *plan.values_], plan.patterns[stage]):
            if not variables(pattern) & set(plan.cursors):
                continue
            value = pattern
            if Term("Semantics_3a_widen32", (var(name),)) in turn:
                value = plan.normal(Term("Semantics_3a_widen32", (pattern,)))
            if value.name != ".Semantics_3a_Good" or value.args[0].name != ".Semantics_3a_Word":
                raise Unsupported("a loop over something else than row numbers")
            index = substitute(value.args[0].args[0], known)
            if tour:
                table = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Table", plan.visits.args),))
                found.append(plan.normal(Term("Semantics_3a_enter", (table, index))))
                continue
            found.append(tuple(index if n == rows[0] else var(n) for n in names))
        return found

    def along(outer, visits, at):
        """What the condition says about the cursor of a loop over the second table."""
        return Term(condition.name, (outer, zero, visits, *condition.args[3:7], at, condition.args[8]))

    def premises(stage, outer, inner, args, visits=None):
        """What the condition has to give a call, with its budgets."""
        if stage == loops:
            return [*(allowed(inner, args, c) for c in conditions), *(substitute(c, dict(zip(names, args))) for c in extra)]
        node = args[:len(names)]
        return [allowed(outer, node), Term("Recursion_3a_landed", (place(node),)),
                *(substitute(t, dict(zip(names, node))) for t in tested), *(along(outer, visits, h) if tour else allowed(inner, h) for h in heads(stage, args))]

    def claimed(value):
        """The claim about a value of the query."""
        if own is None:
            return Term("Recursion_3a_answered", (value(plan),))
        return Term("Recursion_3a_agreed", (owned(value(own)), value(plan)))

    def walked(stage, n, visits, args=None):
        return claimed(lambda p: p.walk(n, stage, visits, p.exact, *p.state(stage, args)))

    def owed(stage, n, visits, outer, inner, args, known=0):
        whole = walked(stage, n, visits, args)
        for premise in reversed(premises(stage, outer, inner, args, visits)[known:]):
            whole = implies(premise, whole)
        return whole

    out = written
    # A number that a call adds to stays a word, and below its limit the
    # addition does not overflow.
    level = plan.normal(plan.level(loops, var("k"), None, plan.exact, *plan.state(loops)))
    sums = {t.args[2] for t in terms(level) if t.name == "Semantics_3a_safe"} if plan.reduced else set()
    limits = {n: sorted({t.args[1].args[0] for t in terms(level) if t.name == "Signed_3a_compare" and t.args[0] == var(n)
                         and t.args[1].name == "#" and 0 < t.args[1].args[0] < 254}) for n in plan.reduced if var(n) in sums}
    # A loop comes after the tests of its query, so it has to know them.
    below = lambda n, limit: Term("Cmp.is__le", (Term("Signed_3a_compare", (var(n), Term("#", (limit,)))),))
    tested = [below(n, k) for n, ks in limits.items() for k in ks] if loops else []
    if len(tested) > len(limits):
        raise Unsupported("a number with several limits beside a loop")
    depth, last = plan.depth, plan.last
    # In a two-table visit, the recursive and loop bounds are
    # independent. Keep both inequalities in the induction:
    #   rest(cutoff,depth) <= inner  and  1+inner <= n.
    # Recursive calls spend one level and one call. Sibling steps
    # spend only a loop visit. With no levels left, the guard stops.
    timed = last is not None and bool(loops)
    if timed and not tour:
        raise Unsupported("expected visits through two tables beside a depth-limited loop")
    strict = timed and limits == {depth: [last + 1]}
    if last is not None and not strict and limits != {depth: [last]}:
        raise Unsupported(f"expected one number with a limit, the depth (found {limits})")
    if timed:
        # The source guard is either depth >= K or depth > K. Carry
        # the matching continuation test into each loop of this call.
        comparison = Term("Signed_3a_compare", (var(depth), Term("#", (last + int(strict),))))
        tested = [Term("Cmp.is__lt" if strict else "Cmp.is__le", (comparison,))]
        cutoff = Term("Cmp.is__ge" if strict else "Cmp.is__gt", (comparison,))
    words = [f"+word_{n}: Rec.Yes(Rec.word_at({63 if n == depth else 64}n,{n}))" for n in limits]

    def word(name, arg):
        """A number of a nested call is a word again."""
        if arg == var(name):
            return f"word_{name}"
        if arg.name == "Semantics_3a_sum" and arg.args[0] == Term("#", (64,)):
            return f"Rec.summed({', '.join(map(show, arg.args[1:]))})"
        raise Unsupported(f"expected {name} or a sum with it in a nested call")
    state = binders({**plan.types, **{c: "Nat" for c in union}})
    whole = ", ".join([*names, *union])
    budgets = "+outer: Nat, +inner: Nat"
    if loops:
        choices = "".join(f"    case {j}n: {show(owed(j, var('n'), var('f'), var('outer'), var('inner'), tuple(map(var, plan.scope(j)))))}\n"
                          for j in range(loops))
        out.append(f"""# What the condition promises at each stage. One budget counts the steps
# from the row of the call, the other those from the cursor of a loop.
def owed(+n: Nat, stage: Nat, +f: Nat, +all: Nat, {budgets}, {state}) -> Bool:
  match stage:
{choices}    case {loops}n: {show(owed(loops, var("n"), zero, var("outer"), var("inner"), here))}
    case _: True{{}}
""")
    else:
        out.append(f"""def owed(+n: Nat, {budgets}, {state}) -> Bool:
  {show(owed(0, var("n"), zero, var("outer"), var("inner"), here))}
""")

    def owed_text(stage, n, f, outer, inner, args):
        args = list(args)
        return call("owed", n, *([f"{stage}n", f, "all"] if loops else []), outer, inner,
                    *args[:len(names)], *filled(plan, stage, union, args))

    def claim(stage, visits, args, outer, inner, looping, kept=()):
        """An earlier step of the induction, with its budgets."""
        n = "n1" if stage == loops else "1n+n1"
        if timed and stage < loops:
            return call("total", n, f"{stage}n", visits, "all", outer, *args[:len(names)], *filled(plan, stage, union, args),
                        "deep", "counts", f"word_{depth}")
        if last is not None:
            if args[names.index(depth)].replace(" ", "") != f"S.sum(64n,{depth},1n)":
                raise Unsupported("expected a nested call one level deeper")
            args[names.index(depth)] = "e"
            if timed:
                total = call("total", n, f"{stage}n", "0n", "all", inner, *args, *["0n"] * len(union), "deep", "deep_e", "word_e")
                return f"+e => +deep_e => +word_e => {total}"
            return f"+e => +deep_e => +word_e => {call('total', n, inner, *args, 'deep_e', 'word_e')}"
        if not loops:
            return call("total", n, inner, *args, "deep", *kept)
        if tour:
            return call("total", n, f"{stage}n", visits, "all", outer, *args[:len(names)], *filled(plan, stage, union, args), "deep", *kept)
        # What is known about each budget: its place below the number of
        # calls and below the number of rows. The cursor of a loop has a
        # step less than the row of its call, see margin.
        first = {"k": "Rec.less(1n+k,n1,deep)" if looping else "deep", "k1": "deep1"}.get(inner, "deep")
        wide = {"k": "Rec.less(1n+k,all,wide)", "k1": "Rec.less(1n+k1,all,wide1)"}.get(inner, "wide")
        if stage == loops:
            bounds = first, first, wide, wide, f"Rec.within_same(1n+{inner})"
            visits, outer = f"1n+{inner}", inner
        else:
            step = "Rec.less(2n+k,1n+n1,deep)" if looping and inner == "k" else first
            bounds = "deep1" if looping else "deep", step, "wide1" if looping else "wide", wide, "left" if visits == "f" else wide
        return call("total", n, f"{stage}n", visits, "all", outer, inner, *args[:len(names)],
                    *filled(plan, stage, union, args), *bounds, *kept)

    def case(stage, outer, inner):
        """One stage, where each budget is used up or has a step left."""
        name = f"total{stage}_" + ("" if stage == loops else "s" if outer else "z") + {None: "", False: "z", True: "s"}[inner]
        params = {**({"k1": "Nat"} if outer else {}), **({"k": "Nat"} if inner else {}),
                  **({"inner": "Nat"} if inner is None else {}), "n1": "Nat",
                  **({"f": "Nat"} if stage < loops else {}), **more, **plan.types,
                  **{c: "Nat" for c in plan.cursors_of(stage)}}
        b1 = succ(var("k1")) if outer else zero
        b = var("inner") if inner is None else succ(var("k")) if inner else zero
        if tour and stage < loops:
            del params["inner"]
            b = b1
        mine = tuple(map(var, plan.scope(stage)))
        spent = timed and b == zero
        given = premises(stage, b1, b, mine, succ(var("f")) if stage < loops else zero)
        goal = walked(stage, succ(var("n1")), succ(var("f")) if stage < loops else zero)
        hyps = [f"Rec.truth({show(g)},on{i})" for i, g in enumerate(given)]
        # Each fact, and its proof from the premises.
        facts = []

        def paths(position, budget, hyp, condition=condition):
            if tour:
                # A place in the second table is given by itself.
                second = not isinstance(position, tuple)
                at = position if second else place(position)
                hops = condition.args[4]
                fixed = [show(t) for t in (hops, *condition.args[5:7], at)]
                if spent:
                    facts.append((cutoff, "stopped"))
                    return
                if budget == zero:
                    facts.append((Term("Recursion_3a_gone", (at,)), call("Rec.tour_spent", fixed[0], *fixed, hyp)))
                    return
                fixed.append(show(condition.args[8]))
                m = budget.args[0]
                here_at = (zero, succ(var("f"))) if second else (Term("#", (1,)), zero)
                facts.append((Term("Recursion_3a_present", (at,)),
                              call("Rec.tour_standing", show(here_at[0]), show(m), show(here_at[1]), fixed[0], *fixed, hyp)))
                for j, hop in enumerate(items_of(hops)):
                    if (hop.args[0] == Term(".True")) == second:
                        g = var("f") if second else zero
                        facts.append((Term("Recursion_3a_hopping", (m, here_at[0], g, Term("#", (j,)), hops, *condition.args[5:7], at, condition.args[8])),
                                      call("Rec.hop_second" if second else "Rec.hop_first", f"{j}n", show(m), *([show(g)] if second else []), *fixed, hyp)))
                return
            at, table = place(position, condition), condition.args[4]
            shown = ", ".join([show(condition.args[3]), show(table), show(at), hyp])
            if budget == zero:
                facts.append((Term("Recursion_3a_gone", (at,)), f"Rec.spent({show(condition.args[3])}, {shown})"))
                return
            facts.append((Term("Recursion_3a_present", (at,)), f"Rec.standing({show(budget)}, {show(condition.args[3])}, {shown})"))
            for j in range(len(items_of(condition.args[3]))):
                facts.append((Term("Recursion_3a_leads", (budget.args[0], Term("#", (j,)), condition.args[3], table, at)),
                              f"Rec.led({j}n, {show(budget.args[0])}, {shown})"))

        promises = []
        for n, ks in limits.items():
            for limit in ks:
                facts.append((implies(below(n, limit),
                                      Term("Semantics_3a_safe", (Term(".Semantics_3a_Plus"), Term("#", (63,)), var(n), Term("#", (1,))))),
                              f"Rec.room({n},{limit}n,(Rec.small({limit}n,Unit{{}}),Rec.small({limit}n,Unit{{}})),Rec.small({limit+1}n,Unit{{}}),{f'Lim.word(63n,{n},word_{n})' if n == depth else f'word_{n}'})"))
        if stage == loops:
            for c, hyp in zip(conditions, hyps):
                paths(here, b, hyp, c)
            facts += list(zip(given, hyps))[len(conditions):]
        elif outer:
            facts.append((given[1], hyps[1]))
            facts += list(zip(given, hyps))[2:2 + len(tested)]
            paths(here, b1, hyps[0])
            for position, hyp in zip(heads(stage, mine), hyps[2 + len(tested):]):
                paths(position, b, hyp)
        for s, visits, args in plan.asks[stage]:
            # The rounds that are left bound the steps from the cursor.
            spots = [place(h) for h in heads(stage, mine)] if stage < loops and not tour else []
            here_ = place(args) if s == loops else None
            for k in ["k"] if here_ in spots else [k for k in ("k", "k1") if k in params and (tour or k == "k" or visits != var("f"))]:
                shown = list(map(show, args))
                if here_ in spots:
                    # A call on the cursor itself, with all that is left.
                    at = spots.index(here_) + 2 + len(tested)
                    promise = owed(s, var("n1"), zero, b, b, args, known=1)
                    text = owed_text(s, "n1", "0n", show(b), show(b), shown)
                    proof = f"Rec.meant({show(given[at])},{show(promise)},{hyps[at]},owed{len(promises)})"
                    first = k = show(b)
                elif s == loops:
                    promise, first = owed(s, var("n1"), zero, var(k), var(k), args), k
                    text = owed_text(s, "n1", "0n", k, k, shown)
                    proof = f"owed{len(promises)}"
                else:
                    first = "k" if stage == loops else "k1"
                    whole_ = succ(var("n1")), visits, succ(var(first)), succ(var(k)) if tour else var(k), args
                    first = "1n+" + first
                    # A loop also knows that its row is there.
                    known = 1 if stage == loops else 2 + len(tested)
                    promise = owed(s, *whole_, known=known)
                    text = owed_text(s, "1n+n1", show(visits), first, first if tour else k, shown)
                    proof = f"owed{len(promises)}"
                    for i in range(known):
                        proof = f"Rec.meant({show(given[i])},{show(owed(s, *whole_, known=i + 1))},{hyps[i]},{proof})"
                earlier = claim(s, show(visits) if visits is not None else "0n", shown, first, k, stage < loops,
                                [] if last is not None else [word(n, args[names.index(n)]) for n in limits])
                if last is not None and s == loops:
                    # Only a depth that passed the test leaves a call for this one.
                    test = tested[0] if timed else below(depth, last)
                    promise = implies(test, promise)
                    fits, room = (f"(Rec.small({n}n,Unit{{}}),Rec.small({n}n,Unit{{}}))" for n in (last, last + 1))
                    answer = [*shown]
                    answer[names.index(depth)] = "e"
                    answer = owed_text(s, "n1", "0n", k, k, answer)
                    fuel, premise = ("1n+" + k, "counts") if timed else ("n1", "deep")
                    earlier = f"Lim.call_deeper({depth},{last}n,{fuel},e => {answer},{fits},{room},word_{depth},{premise},{earlier})"
                    if strict:
                        earlier = (f"Lim.strict({depth},{last}n,Rec.small({last}n,Unit{{}}),Rec.small({last+1}n,Unit{{}}),"
                                   f"word_{depth},{text},{earlier})")
                    text = f"Rec.implies({show(test)},{text})"
                promises.append((text, earlier))
                facts.append((promise, proof))
        ons = [f"on{i}" for i in range(len(given))]
        end = show(goal)
        result = end
        for i in reversed(range(len(given))):
            result = f"Rec.implies(b{i},{result})"
        text = ", ".join([*(f"+{p}: {t}" for p, t in params.items()), *(f"b{i}: Bool" for i in range(len(given))),
                          *(f"+on{i}: {{b{i} == {show(g)} : Bool}}" for i, g in enumerate(given)),
                          *(f"+owed{i}: Rec.Yes({p})" for i, (p, _) in enumerate(promises)), *words])
        if spent:
            text += f", +stopped: Rec.Yes({show(cutoff)})"
        body = ""
        for i in range(len(given)):
            pattern = ["True{}"] * i + ["False{}"] + ["_"] * (len(given) - i - 1)
            body += f"    case {' '.join(pattern)}: {{==}}\n"
        if stage < loops and spent:
            apart = "Lim.apart" if strict else "Lim.after_open"
            body += (f"    case {' '.join(['True{}'] * len(given))}: "
                     f"Empty.absurd(Rec.Yes({end}),{apart}({show(comparison)},stopped,{hyps[2]}))\n")
        elif stage < loops and not outer:
            body = "".join(f"    case {' '.join(x)}: {{==}}\n" for x in (["False{}", *["_"] * (len(given) - 1)], ["True{}", "False{}", *["_"] * (len(given) - 2)]))
            rest = end
            for i in reversed(range(2, len(given))):
                rest = f"Rec.implies(b{i},{rest})"
            at, table = show(place(here)), condition.args[4]
            routes_ = show(condition.args[4 if tour else 3])
            gone = (call("Rec.tour_spent", routes_, routes_, *map(show, condition.args[5:7]), at, hyps[0]) if tour
                    else f"Rec.spent({routes_},{routes_},{show(table)},{at},{hyps[0]})")
            body += (f"    case True{{}} True{{}} {' '.join('+b' + str(i) for i in range(2, len(given)))}: "
                     f"Empty.absurd(Rec.Yes({rest}),Rec.apart({at},{hyps[1]},{gone}))\n")
        else:
            level = claimed(lambda p: p.level(stage, var("n1"), var("f"), p.exact, *p.state(stage)))
            # A recursive call in a loop needs both the open depth
            # guard of its caller and the route from the field.
            required = [*extra, *tested] if timed else extra
            out.extend(decided(plan, name, params, end, level, facts, required, local))
            passed = ", ".join(params)
            body += f"    case {' '.join(['True{}'] * len(given))}: {name}_level({passed}, {', '.join(p for _, p in facts)})\n"
        out.append(f"""def {name}({text}) -> Rec.Yes({result}):
  match {' '.join(f'b{i}' for i in range(len(given)))}:
{body}""")
        stop = []
        if spent:
            ended = f"Lim.stopped_at(63n,{last+1}n,{depth},Rec.small({last+1}n,Unit{{}}),word_{depth},counts)"
            if not strict:
                ended = (f"Lim.after_limit(63n,{depth},{last}n,Rec.small({last}n,Unit{{}}),"
                         f"Rec.small({last+1}n,Unit{{}}),word_{depth},{ended})")
            stop.append(ended)
        return call(name, *params, *map(show, given), *["{==}"] * len(given), *(p for _, p in promises), *(f"word_{n}" for n in limits), *stop)

    cases = {}
    for stage in range(loops + 1):
        # A budget that is used up only allows a path that has ended.
        options = ((False, False), (False, True)) if stage == loops else ((False, None), (True, False), (True, True))
        if tour and stage < loops:
            options = (False, None), (True, None)
        cases[stage] = [(outer, inner, case(stage, outer, inner)) for outer, inner in options]

    def absurd(n, stage, f):
        return call("owed", n, *([stage, f, "all"] if loops else []), "outer", "inner", whole)

    if tour:
        body = ""
        for s in range(loops):
            # A path in the second table counts the visits that the loop has left.
            mine = tuple(map(var, plan.scope(s)))
            given = premises(s, var("inner"), None, mine, zero)
            cursor = given[-1]
            text = show(walked(s, succ(var("n1")), zero))
            proof = call("Rec.idle", "inner", *map(show, cursor.args[3:]), text)
            text = f"Rec.implies({show(cursor)},{text})"
            for premise in reversed(given[:-1]):
                proof = f"Rec.past({show(premise)},{text},{proof})"
                text = f"Rec.implies({show(premise)},{text})"
            body += f"    case 1n+ +n1 {s}n 0n +inner:\n      {proof}\n"
            for outer, _, text in cases[s]:
                body += f"    case 1n+ +n1 {s}n 1n+ +f {'1n+ +k1' if outer else '0n'}:\n      {text}\n"
        for _, inner, text in cases[loops]:
            body += f"    case 1n+ +n1 {loops}n _ {'1n+ +k' if inner else '0n'}:\n      {text}\n"
        goal = lambda n, stage, f: call("owed", n, stage, f, "all", "inner", "inner", whole)
        body = f"    case 0n +stage +f +inner: Empty.absurd(Rec.Yes({goal('0n', 'stage', 'f')}),Rec.never(deep))\n{body}    case 1n+_ {beyond(plan)} _ _: {{==}}\n"
        counts = [f"+counts: Rec.Yes(Rec.within(1n+Lim.rest({last+1}n,{depth}),1n+inner))"] if timed else []
        out.append(f"""def total(n: Nat, stage: Nat, f: Nat, +all: Nat, inner: Nat, {listed(state, "+deep: Rec.Yes(Rec.within(1n+inner,n))", counts, words)}) -> Rec.Yes({goal("n", "stage", "f")}):
  match n stage f inner:
{body}""")
    elif loops:
        hyps = ("+deep1: Rec.Yes(Rec.within(1n+outer,n)), +deep: Rec.Yes(Rec.within(margin(stage,inner),n)), "
                "+wide1: Rec.Yes(Rec.within(1n+outer,all)), +wide: Rec.Yes(Rec.within(1n+inner,all)), +left: Rec.Yes(Rec.within(1n+inner,f))")
        body = "".join(f"    case 0n {s}n +f +outer +inner: Empty.absurd(Rec.Yes({absurd('0n', f'{s}n', 'f')}),Rec.never(deep))\n"
                       for s in range(loops + 1)) + f"    case 0n {beyond(plan)} _ _ _: {{==}}\n"
        for s in range(loops):
            body += f"    case 1n+ +n1 {s}n 0n +outer +inner: Empty.absurd(Rec.Yes({absurd('1n+n1', f'{s}n', '0n')}),Rec.never(left))\n"
            for outer, inner, text in cases[s]:
                pattern = "1n+ +k1" if outer else "0n", {None: "+inner", True: "1n+ +k", False: "0n"}[inner]
                body += f"    case 1n+ +n1 {s}n 1n+ +f {' '.join(pattern)}:\n      {text}\n"
        for _, inner, text in cases[loops]:
            body += f"    case 1n+ +n1 {loops}n _ +outer {'1n+ +k' if inner else '0n'}:\n      {text}\n"
        body += f"    case 1n+_ {beyond(plan)} _ _ _: {{==}}\n"
        cursor = "".join(f"    case {s}n: 2n+inner\n" for s in range(loops))
        out.append(f"""def margin(stage: Nat, inner: Nat) -> Nat:
  match stage:
{cursor}    case _: 1n+inner

def total(n: Nat, stage: Nat, f: Nat, +all: Nat, outer: Nat, inner: Nat, {listed(state, hyps, words)}) -> Rec.Yes({call("owed", "n", "stage", "f", "all", "outer", "inner", whole)}):
  match n stage f outer inner:
{body}""")
    else:
        body = f"    case 0n +inner: Empty.absurd(Rec.Yes({call('owed', '0n', 'inner', 'inner', whole)}),Rec.never(deep))\n"
        for _, inner, text in cases[0]:
            body += f"    case 1n+ +n1 {'1n+ +k' if inner else '0n'}:\n      {text}\n"
        left = "inner" if last is None else f"Lim.rest({last + 1}n,{depth})"
        out.append(f"""def total({listed("n: Nat, inner: Nat", state, f"+deep: Rec.Yes(Rec.within(1n+{left},n))", words)}) -> Rec.Yes({call("owed", "n", "inner", "inner", whole)}):
  match n inner:
{body}""")

    if loops and plan.visits != plan.budget and not tour:
        raise Unsupported("expected loops over the table that bounds the calls")
    walk = typed(plan, loops, "1n+n", "0n", "S.Exact{}", show)
    same_ = "Rec.within_same(1n+n)"
    steps = var("n")
    if timed:
        steps = condition.args[0]
        promised = call("total", "1n+n", f"{loops}n", "0n", "all", show(steps), *names, *["0n"] * len(union),
                        f"Lim.tour_room({last+1}n,{depth},1n+n,deep)", f"Lim.start_tour({last+1}n,{depth})",
                        f"Lim.positive({depth},POSITIVE)")
    elif last is not None:
        steps = condition.args[1]
        promised = call("total", "1n+n", show(steps), *names, "deep", f"Lim.positive({depth},POSITIVE)")
    else:
        promised = (call("total", "1n+n", f"{loops}n", "0n", "all", "n", *names, *["0n"] * len(union), same_, *(f"word_{n}" for n in limits)) if tour
                else call("total", "1n+n", f"{loops}n", "1n+n", "all", "n", "n", *names, *["0n"] * len(union), *[same_] * 5, *(f"word_{n}" for n in limits))
                if loops else call("total", "1n+n", "n", *names, same_, *(f"word_{n}" for n in limits)))
    # The parts of the condition, each from the whole of it.
    parts = [show(p) for p in [*premises(loops, steps, steps, here), *([signed] if signed else [])]]
    both, given, proof = f"S.bit({parts[-1]})", promised, "ok"
    after = [both]
    for part in reversed(parts[:-1]):
        both = f"S.choose(S.bit({part}),{both},S.bit(False{{}}))"
        after.insert(0, both)
    whole_ = f"Rec.answered({walk})"
    if own:
        checked, walk = typed(own, loops, "1n+n", "0n", "S.Exact{}", show), local + walk
        whole_ = f"Rec.agreed({checked},{walk})"
    held = []
    for part, rest_ in zip(parts, after[1:]):
        held.append(f"Rec.first_part({part},{rest_},{proof})")
        proof = f"Rec.last_part({part},{rest_},{proof})"
    held.append(f"Rec.holds({parts[-1]},{proof})")
    if signed:
        given = given.replace("POSITIVE", held.pop())
        parts.pop()
    for i, part in enumerate(parts):
        after = whole_
        for other in reversed(parts[i + 1:]):
            after = f"Rec.implies({other},{after})"
        given = f"Rec.meant({part},{after},{held[i]},{given})"
    return "\n\n".join([*out, *conclusion(plan, show, len(union), supplied_laws, both, given, len(parts) > 1, limits, words if last is None else (), own)])


def limited_conclusion(plan, show, condition, given, law, alias, model, walk, agreed, kept, source, captured, formal, listing, seen):
    """The laws about a query with a depth limit, whose number of calls waits for the depth."""
    depth, last = plan.depth, plan.last
    names = plan.entry(show)
    waits = names[plan.names.index(depth) - 1]
    calls = calls_left(plan, waits)
    known = f"Equal.sym(Nat,{calls},{last + 2}n,Lim.known({waits},{last + 2}n))"
    at = lambda text, n: text.replace("1n+n", n, 1)
    copied = "".join(f"  +{p} = {p}\n" for p in plan.names)
    result = lambda n: f"(&a: {plan.atom} -> {{{seen}({at(model, n)}) == {plan.some}{{a}} : {plan.result}}})"
    same = lambda a, b: f"{{{seen}({at(model, a)}) == {seen}({at(source, b)}) : {plan.result}}}"
    entry = ", ".join(names)
    condition = condition.lstrip("+")
    out = [f"""def entered_total(+n: Nat, {formal}, +{condition}, +deep: Rec.Yes(Rec.within(1n+Lim.rest({last + 1}n,{depth}),1n+n))) ->
  {result("1n+n")}:
  %Equal.sym(S.Value,{model},{walk},
    {agreed}) : {result("1n+n").replace(model, "_")}
  Rec.given_{plan.kind}({walk},{kept},
    {given})
""", f"""def bounded_total(+n: Nat, +c: Nat, {formal}, +{condition}, +deep: Rec.Yes(Rec.within(1n+Lim.rest({last + 1}n,{depth}),1n+n)), same_c: {{1n+n == c : Nat}}) ->
  {result("c")}:
  %same_c : {result("_")}
  entered_total(n,{listing},ok,deep)
""", f"""def {law}({listing}, ok):
{copied}  bounded_total({last + 1}n,{calls},{entry},ok,Lim.started({last}n,{names[plan.names.index(depth)]}),{known})
""", f"""def entered(+n: Nat, {formal}) -> {same("1n+n", "1n+n")}:
  %Equal.sym(S.Value,{model},{walk},
    {agreed}) :
    {{{seen}(_) == {seen}({source}) : {plan.result}}}
  %Equal.sym(S.Value,{source},{walk},
    {captured}) :
    {{{seen}({walk}) == {seen}(_) : {plan.result}}}
  {{==}}
""", f"""def bounded(+n: Nat, +c: Nat, {formal}, same_c: {{1n+n == c : Nat}}) -> {same("c", "c")}:
  %same_c : {same("_", "_")}
  entered(n,{listing})
""", f"""def translation({formal}) ->
  {{M.run({listing}) == {seen}(G.eval(C.tree(),C.inputs({listing}),S.Exact{{}})) : {plan.result}}}:
  bounded({last + 1}n,{calls},{entry},{known})
"""]
    return [*out, *([alias] if alias else [])]


def conclusion(plan, show, cursors, supplied_laws, both, given, shared=False, limits=(), words=(), own=None):
    """The laws about the query, from its answer below the condition `both`."""
    loops, more, names = plan.loops, plan.more, plan.names
    local = "User." if own else ""
    out = []
    seen = "S.predicate" if plan.kind == "bit" else ""
    listing = ", ".join(names)
    values = [show(v) for v in plan.inputs]
    model = call(f"M.{plan.model}", "1n+n", *([f"{loops}n", "0n"] if loops else []),
                 *(["S.Fault{}"] * (len(plan.model_locals[loops]) if loops else 0)), *values)
    walk = typed(plan, loops, "1n+n", "0n", "S.Exact{}", show)
    agreed = call("modelled", "1n+n", *([f"{loops}n", "0n"] if loops else []), *["S.Fault{}"] * len(plan.locals_), *values)
    source_ = call("source", "1n+n", *more, "S.Exact{}", *values, "G.EmptyEnv{}")
    captured = call("captured", "1n+n", *(["0n", "0n"] if loops else []), *more, "S.Exact{}", *["S.Fault{}"] * len(plan.locals_), *values, "G.EmptyEnv{}")
    # A condition on two tables counts the rounds of a loop by the second.
    rounds_of = show(plan.visits) if loops and plan.visits != plan.budget else "n"
    setup = "".join(f"  +{p} = {p}\n" for p in names) + f"  +n = {show(plan.budget)}\n" + (f"  +all = Rec.more({rounds_of})\n" if loops else "")
    kept = call("answers_has", "1n+n", *([f"{loops}n", "0n", "all"] if loops else []), *names, *["0n"] * cursors)
    law = "Safety.total" if supplied_laws else "L.defined"
    mark = "+" if shared else ""
    alias = "" if supplied_laws else f"def Safety.total({listing}, ok):\n  L.defined({listing}, ok)\n\n"
    formal = binders(plan.types)
    again = "  +ok = ok\n" if mark and not plan.reduced else ""
    # The rounds of a loop have to be the rows of its table.
    rounds = f"  +n = {show(plan.budget)}\n  +all = Rec.more({rounds_of})\n" if loops else ""
    calls = "" if loops else "+n: Nat, "
    fixed = {"n": show(plan.budget), "all": f"Rec.more({show(plan.visits)})"} if loops else {}
    stated = lambda text: re.sub(r"\b(n|all)\b", lambda m: fixed.get(m[1], m[1]), text)
    given_ = f"""{mark}ok: {{{stated(both)} == S.bit(True{{}}) : S.Value}}{"".join(", " + w for w in words)}"""
    lowered = [f"Rec.lowered({n})" for n in limits]
    if plan.last is not None:
        if loops:
            given, walk, kept, source_, captured = (
                re.sub(r"\ball\b", fixed["all"], t) for t in (given, walk, kept, source_, captured))
        return limited_conclusion(plan, show, given_, given, law, alias, model, walk, agreed, kept, source_, captured, formal, listing, seen)
    if own:
        # `source` and `walk` here are those that check the calls.
        checked, walk = typed(own, loops, "1n+n", "0n", "S.Exact{}", show), local + walk
        settled = call("captured", "1n+n", *(["0n", "0n"] if loops else []), *more, "S.Exact{}", *["S.Fault{}"] * len(own.locals_), *values, "G.EmptyEnv{}")
        steps = f"""  %Equal.sym(S.Value,{source_},{checked},
    {settled}) :
    {{_ == {local}{source_} : S.Value}}
  %Equal.sym(S.Value,{local}{source_},{walk},
    {local}{captured}) :
    {{{checked} == _ : S.Value}}
  Rec.agreed_same({checked},{walk},{given})
"""
        law = f"def Safety.calls({listing}, ok):\n{setup}"
        if not plan.reduced:
            return [f"{law}{again}{steps}"]
        # The entry is one use of a theorem about numbers that are reduced.
        return [f"""def agreement({calls}{formal}, {given_}) ->
  {{{stated(source_)} == {local}{stated(source_)} : S.Value}}:
{rounds}{steps}""", f"{law}  agreement({listed([] if loops else 'n', plan.entry(show), 'ok', lowered)})\n"]
    defined, translated = f"def {law}({listing}, ok):\n{setup}{again}", f"""def translation({formal}) ->
  {{M.run({listing}) == {seen}(G.eval(C.tree(),C.inputs({listing}),S.Exact{{}})) : {plan.result}}}:
{setup.replace("".join(f"  +{p} = {p}{chr(10)}" for p in names), "")}"""
    uses = []
    if plan.reduced:
        # The entry is one use of two theorems about numbers that are reduced.
        entry = listed([] if loops else ["n"], plan.entry(show))
        uses = [f"{defined}  entered_total({listed(entry, "ok", lowered)})\n", f"{translated}  entered({entry})\n"]
        defined = f"""def entered_total({calls}{formal}, {given_}) ->
  (&a: {plan.atom} -> {{{seen}({stated(model)}) == {plan.some}{{a}} : {plan.result}}}):
{rounds}"""
        translated = f"""def entered({calls}{formal}) -> {{{seen}({stated(model)}) == {seen}({stated(source_)}) : {plan.result}}}:
{rounds}"""
    out.append(f"""{defined}  %Equal.sym(S.Value,{model},{walk},
    {agreed}) : (&a: {plan.atom} -> {{{seen}(_) == {plan.some}{{a}} : {plan.result}}})
  Rec.given_{plan.kind}({walk},{kept},
    {given})
""")
    out.append(f"""{translated}  %Equal.sym(S.Value,{model},{walk},
    {agreed}) :
    {{{seen}(_) == {seen}({source_}) : {plan.result}}}
  %Equal.sym(S.Value,{source_},{walk},
    {captured}) :
    {{{seen}({walk}) == {seen}(_) : {plan.result}}}
  {{==}}
""")
    out += [*uses, *([alias] if alias else [])]
    return out


def example(plan):
    """A row without links meets the condition.

    The smallest negative link is too large for the numbers that the
    kernel evaluates, so its sign is all that the proof may use.
    """
    steps = [t for c in plan.conditions for t in terms(c) if t.name in (".Semantics_3a_Step", ".Semantics_3a_Need")]
    if any(t not in ("Nat", "List<&2, List<&2, Nat>>") for t in plan.types.values()):
        return None
    links = {t.args[1].args[0] for t in steps}
    row = Term(".Nil")
    for column in reversed(range(1 + max(links, default=0))):
        row = Term(".Con", (var("j") if column in links else Term("#", (0,)), row))
    rows = Term(".Con", (row, Term(".Nil")))
    values = {n: Term("#", (0,)) if t == "Nat" else rows for n, t in plan.types.items()}
    wide = lambda t: Term("Bits_3a_extend", (Term("#", (31,)), Term("#", (32,)), t))
    zero = Term("#", (0,))
    test = Term("Signed_3a_compare", (wide(var("j")), zero))
    # Bend computes this extension, but the terms here leave it alone.
    if any(plan.normal(substitute(c, values)) != Term(".True") for c in plan.extra):
        return None
    condition = plan.normal(replace(plan.normal(substitute(plan.conditions[0], values)), wide(zero), zero))
    if plan.normal(replace(condition, test, Term(".LT"))) != Term(".True"):
        return None
    show = text_of(plan.book).show
    result = f"{{G.eval(Requires.entry(),C.inputs({', '.join(plan.names)}),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}"
    shown_ = f"S.bit({show(replace(condition, test, var('_')))})"
    if plan.extra:
        rest = "S.bit(True{})"
        for _ in plan.extra[1:]:
            rest = f"S.choose(S.bit(True{{}}),{rest},S.bit(False{{}}))"
        shown_ = f"S.choose({shown_},{rest},S.bit(False{{}}))"
    answer = f"""%Equal.sym(Cmp,Z.compare(D.wide(j),0n),LT{{}},D.negative(j,sign)) :
    {{{shown_} == S.bit(True{{}}) : S.Value}} {{==}}"""
    for name, type_ in reversed(plan.types.items()):
        result = f"(&{name}: {type_} -> {result})"
        answer = f"({show(values[name])},{answer})"
    return f"""def example(+j: Nat, sign: {{Z.high(31n,j) == True{{}} : Bool}}) -> {result}:
  {answer}

def Safety.satisfiable():
  example(Z.weight(31n),D.high(31n))
"""


def inspect(bend, run, source_folder, modules, model, marks):
    """Export the computational terms of the captures and the emitted code."""
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        wanted = [f"{module}.bend" for module in (*ALIASES, "Contracts") if marks or module != "Marks"]
        for name in wanted:
            if (source_folder / name).is_file() and not (folder / name).exists():
                shutil.copyfile(source_folder / name, folder / name)
                wanted += re.findall(r"^import\s+\./(\w+\.bend)", (folder / name).read_text(), re.M)
        for name in ("Capture", "Requires"):
            if f"{name}.bend" in modules:
                (folder / f"{name}.bend").write_text(modules[f"{name}.bend"])
        (folder / "Model.bend").write_text(model)
        if "Target.bend" in modules:
            code = re.findall(
                r"^def (?:(?:code|recursion|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|return\d+|inputs)"
                r"\(.*\n(?:  .*\n)+", modules["Target.bend"], re.MULTILINE)
            (folder / "Target.bend").write_text(
                "import Base\nimport ./Wasm.bend as W\nimport ./Semantics.bend as S\n\n" + "\n".join(code))
        aliases = {a: b for a, b in ALIASES.items() if (folder / f"{a}.bend").exists()}
        (folder / "Inspect.bend").write_text(
            "import Base\n" + "".join(f"import ./{module}.bend as {alias}\n" for module, alias in aliases.items()))
        return Book(exported(bend, run, folder))


def marks_rows(capture):
    """Does the query keep the rows on its path in the bits of a word?"""
    return "marks" in capture.evidence["functions"][0]["deep"]


def eligible(capture):
    return "deep" in capture.evidence["functions"][0]


def propose(bend, run, source_folder, modules, model, capture, contracts, expected, supplied_laws=False):
    """Write PROOF.bend, BACKEND.bend and CALLS.bend for a recursive query.

    The last two are None without a Wasm build and without call conditions.
    """
    if not contracts or not contracts.entry:
        raise Unsupported("a recursive query needs a condition on the rows that it visits")
    if contracts.summaries or expected is not None:
        raise Unsupported("a recursive query with call results or an expected result needs a manual proof")
    book = inspect(bend, run, source_folder, modules, model, marks_rows(capture))
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 20000))
            return proof(book, modules, model, capture, contracts, supplied_laws)
        except RecursionError as error:
            raise Unsupported("the search for a recursive proof reached the recursion limit") from error
        except Neutral as error:
            raise Unsupported("the search could not reduce the exported program") from error
        finally:
            sys.setrecursionlimit(limit)


def proof(book, modules, model, capture, contracts, supplied_laws):
    # A number is a word unless the query can answer a constant such as -1,
    # which the models keep in another form.
    if not capture.predicate and re.search(r"S\.boundary\(", model):
        return proof_of(book, modules, model, capture, contracts, supplied_laws, True)
    return proof_of(book, modules, model, capture, contracts, supplied_laws)


def proof_of(book, modules, model, capture, contracts, supplied_laws, constants=False):
    name, listed_ = re.search(r"^def (deep\d+)\((.*)\) -> S\.Value:$", model, re.M).groups()
    plan = Plan(book, capture, name, constants=constants)
    plan.match_model(listed_.count("S.Value"))
    own = None
    if contracts.calls:
        checked = Term("Contracts_3a_enforce", (Term("Capture_3a_tree"), Term("Requires_3a_rules")))
        own = Plan(book, capture, name, plan.normal(checked), constants)
    condition = plan.plain(plan.normal(Term("Goose_3a_eval", (
        Term("Requires_3a_entry"), Term("Capture_3a_inputs", tuple(map(var, plan.names))), plan.exact))))
    plan.marks = marks_rows(capture)
    if "Target.bend" in modules:
        plan.machine([*capture.record_pointers, *capture.table_pointers], len(capture.evidence["functions"][0]["params"]),
                     "W.limited_frames(" in modules["Target.bend"])

    limits = "" if plan.last is None else "import ./DepthLimit.bend as Lim\n"

    def written():
        script = "\n".join([
            IMPORTS + ("import ./Marks.bend as Marks\n" if plan.marks else "") + limits + """import ./Query.bend as Q
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as L
""" + ("import ./Cursor32.bend as D\n" if plan.loops else ""),
            source(plan, [("replied", plan.modulo, {"m": "Nat"}), ("answers", plan.exact, {})]),
            totality(plan, condition, supplied_laws),
            plan.loops and not plan.marks and example(plan)
            or proof_search.witness(capture, plan.names, contracts.scope["entry"]["requires"])])
        backend = calls = None
        if "Target.bend" in modules:
            backend = IMPORTS + ("import ./FrameRecursion.bend as Fr\n" if plan.frame else "") + limits + "import ./Target.bend as T\nimport ./PROOF.bend as User\n\n" + execution(plan)
        if own:
            calls = "\n".join([IMPORTS + """import ./Query.bend as Q
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Contracts.bend as K
import ./Safety.bend as Safety
import ./PROOF.bend as User
""", source(own, [("answers", own.exact, {})], "K.enforce(C.tree(),Requires.rules())"), totality(plan, condition, own=own)])
            if own.patterns != plan.patterns:
                raise Unsupported("the checks of the calls change what a loop keeps")
        return script, backend, calls

    # Each restart describes the state of a loop in wider terms.
    for _ in range(40):
        try:
            return written()
        except Restart:
            continue
    raise Unsupported("the state of a loop does not settle")
