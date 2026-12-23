"""Propose proofs for queries that run a loop over the rows of a table.

The source tree, the model and the emitted code each unfold one round at a
time. The rounds that are left stay closed, so that one round is a finite
tree of tests. A goal that arrives at the next round again is an instance of
the goal before. Generalising both, until every arrival fits, gives the
statement for the induction: a value that a round changes becomes a variable,
and two values that always change together share one variable. Bend and BendTT
check every proposal against the actual interpreters.
"""

import re
import shutil
import sys
import tempfile
from itertools import product
from pathlib import Path

import proof_search
from proof_paths import _reduction_lock, replace, terms
from proof_recursion import ALIASES, IMPORTS, RUN, Search, Text, call, substitute, var, variables
from trusted.capture import query_loops
from proof_terms import Book, Neutral, Term, Unsupported

# The functions that expand a loop, with the rounds that are left as the
# first argument.
EXPANDED = ("Goose_3a_descend", "Goose_3a_walk", "Wasm_3a_restarts", "Wasm_3a_rounds__left", "Wasm_3a_unroll")
FUEL = var("n")
UNLESS = "Recursion_3a_unless"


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


def generalise(types, old, new, taken):
    """The most specific statement that covers both, and its new variables."""
    pairs, kinds = {}, {}

    def opened(a, b, ty):
        if (a, b) not in pairs:
            if ty is None:
                raise Unsupported(f"no type for the part of a round {a.pretty()[:120]} / {b.pretty()[:120]}")
            if a.name.startswith("$") and a.name[1:] not in kinds and a.name[1:] not in taken:
                name = a.name[1:]
            else:
                name = next(n for i in range(1000) if (n := f"x{i}") not in kinds and var(n) not in used)
            pairs[a, b] = var(name)
            kinds[name] = ty
        return pairs[a, b]

    used = {t for side in (*old, *new) for t in terms(side) if t.name.startswith("$")}

    def visit(a, b, ty, seen=frozenset()):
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

    return tuple(visit(a, b, None) for a, b in zip(old, new)), kinds


def match(pattern, term, names, found):
    if pattern.name.startswith("$") and pattern.name[1:] in names:
        return found.setdefault(pattern.name[1:], term) == term
    if pattern.name != term.name or len(pattern.args) != len(term.args):
        return False
    if pattern.name == "#":
        return pattern == term
    return all(match(a, b, names, found) for a, b in zip(pattern.args, term.args))


class Widen(Exception):
    """An arrival that the current statement does not cover."""


class Lemma:
    """The statement about any number of remaining rounds."""

    def __init__(self, name, sides, params, kinds):
        self.name = name
        self.sides = sides
        free = set().union(*map(variables, sides)) - {"n"}
        self.params = {**{p: t for p, t in params.items() if p in free}, **{x: t for x, t in kinds.items() if x in free}}
        self.open = set(kinds) & free

    def instance(self, sides):
        found = {}
        if not all(match(a, b, self.open, found) for a, b in zip(self.sides, sides)):
            return None
        return tuple(found[p] if p in self.open else var(p) for p in self.params)


class Loop(Search):
    """Split tests until both sides start their next round."""

    policy = None

    def __init__(self, plan, params, prefix, kind, lemma=None, level=False):
        super().__init__(plan, params, prefix, kind)
        self.text = Rounds(self.params, prefix, "", plan.book.types)
        self.lemma = lemma
        self.level = level
        self.rounds = var("k") if level else FUEL
        self.arrivals = []

    def waits(self, term):
        return self.chain(term)[-1] == self.rounds

    def difference(self, left, right):
        a, b = super().difference(left, right)
        # The tests of the condition come first. The answer mostly asks the
        # same ones, and an excluded input needs no answer.
        if left.name == UNLESS:
            goal, condition = left.args
            a = goal if self.waits(condition) or not condition.args else condition
        return a, b

    def step(self, left, right):
        a, b = self.difference(left, right)
        if left.name == UNLESS and left.args[1] == right == Term(".True"):
            return f"excluded({self.text.show(left.args[0])})"
        if left.name == UNLESS and a.name == ".True":
            return self.memo.setdefault((left, right), "{==}")
        closed = lambda t: t.name.startswith(".") and not t.args
        if (self.waits(a) or self.waits(b)) and all(self.waits(t) or closed(t) for t in (a, b)):
            return self.arrive(left, right)
        for side in (a, b):
            if not self.waits(side) and (tests := self.interval(left, right, self.chain(side)[-1])):
                return self.bounded(left, right, *tests)
        return super().step(left, right)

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

    def arrive(self, left, right):
        sides = tuple(substitute(t, {self.rounds.name[1:]: FUEL}) for t in (left, right))
        if self.lemma is None:
            raise Widen(sides)
        args = self.lemma.instance(sides)
        if args is None:
            raise Widen(sides)
        if self.level:
            return self.told.name(args)
        for a in args:
            self.text.count(a)
        return f"{self.lemma.name}({', '.join(['n', *map(self.text.show, args)])})"

    def fact(self, table, args):
        return f"{self.lemma.name}_goal({', '.join(['k', *map(self.text.show, args)])})"


class Plan:
    def __init__(self, book, types):
        self.book = book
        self.types = types
        book.fuel, book.nodes = 30_000_000, 60_000_000

    def normal(self, term):
        return self.book.quote(self.book.unquote(term))


def suspend(term, budget):
    """Name the rounds after the first one in every expanded loop."""
    if not term.args or term.name == "#":
        return term
    args = tuple(suspend(a, budget) for a in term.args)
    if args[0] == budget and (term.name in EXPANDED or term.name.startswith("Model_3a_rounds")):
        args = (FUEL, *args[1:])
    return Term(term.name, args)


def induct(plan, name, params, left, right, kind, budget):
    """Prove one equality between two programs that run the same rounds."""
    left, right = (plan.normal(suspend(plan.normal(t), budget)) for t in (left, right))
    here = {"n": "Nat", **params}
    lemma, kinds, text = None, {}, ""
    for _ in range(40):
        try:
            if lemma is not None:
                text = turn(plan, lemma, kind)
            search = Loop(plan, here, name + "_start", kind, lemma)
            proof = search.prove(left, right)
            break
        except Widen as widen:
            sides, = widen.args
            if lemma is None:
                lemma = Lemma(name + "_round", sides, params, {})
            else:
                merged, fresh = generalise(plan.types, lemma.sides, sides, params)
                kinds = {**{k: t for k, t in kinds.items() if any(var(k) in terms(s) for s in merged)}, **fresh}
                lemma = Lemma(name + "_round", merged, params, kinds)
    else:
        raise Unsupported(f"{name}: no statement covers every round")
    formal = ", ".join(f"+{p}: {t}" for p, t in here.items())
    return "\n\n".join([text, *search.text.definitions, *search.helpers,
                        f"def {name}({formal}) ->\n  {search.goal(left, right)}:\n  {proof}\n"])


def turn(plan, lemma, kind):
    """One round, given the same statement about the rounds that are left."""
    name = lemma.name
    last = Loop(plan, lemma.params, name + "_last", kind, lemma)
    zero = [plan.normal(substitute(s, {"n": Term("#", (0,))})) for s in lemma.sides]
    base = last.prove(*zero)
    search = Loop(plan, {"k": "Nat", **lemma.params}, name + "_next", kind, lemma, level=True)
    sides = [plan.normal(substitute(s, {"n": Term(".Succ", (var("k"),))})) for s in lemma.sides]
    proof = search.prove(*sides)
    whole = Rounds({"n": "Nat", **lemma.params}, name + "_side", "", plan.book.types)
    for s in lemma.sides:
        whole.count(s)
    goal = f"{{{whole.show(lemma.sides[0])} == {whole.show(lemma.sides[1])} : {kind}}}"
    formal = ", ".join(f"+{p}: {t}" for p, t in lemma.params.items())
    here = ", ".join(lemma.params)
    told = search.told.items()
    show = search.text.show
    facts = [(n, search.fact(search.told, args)) for n, args in told]
    header = ", ".join(search.binders(["k", *lemma.params], facts))
    steps = [f"{name}(k, {', '.join(map(show, args))})" for _, args in told]
    return "\n\n".join([
        *whole.definitions, f"def {name}_goal(+n: Nat, {formal}) -> Data:\n  {goal}",
        *last.text.definitions, *last.helpers, *search.text.definitions, *search.helpers,
        f"def {name}_level({header}) -> {name}_goal(1n+k, {here}):\n  {proof}",
        f"def {name}(n: Nat, {formal}) -> {name}_goal(n, {here}):\n  match n:\n    case 0n: {base}\n"
        f"    case 1n+ +k: {name}_level({', '.join(['k', here, *steps])})"])


EXTRA = """
def flag(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def present(r: Maybe<&2,Bool>) -> Bool:
  match r:
    case Some{_}: True{}
    case None{}: False{}
"""
HELPERS = """
def excluded(b: Bool) -> Rec.Yes(Rec.unless(b,True{})):
  match b:
    case True{}: {==}
    case False{}: {==}

def given(+r: Maybe<&2,Bool>, +b: Bool, on: Rec.Yes(b), ok: Rec.Yes(Rec.unless(present(r),Bool.not(b)))) ->
  (&a: Bool -> {r == Some{a} : Maybe<&2,Bool>}):
  match r b:
    case Some{+a} _: (a,{==})
    case None{} True{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(ok))
    case None{} False{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(on))

def allows(+v: S.Value, ok: {v == S.bit(True{}) : S.Value}) -> Rec.Yes(flag(v)):
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : Rec.Yes(flag(_))
  {==}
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
        return Book((folder / "Inspect.bendtt").read_text()), types


def eligible(capture):
    return "loops" in capture.evidence["functions"][0]


def propose(bend, run, source_folder, modules, model, capture, contracts, expected, supplied_laws=False):
    """Write PROOF.bend and BACKEND.bend for a query with a loop."""
    if not contracts or not contracts.entry:
        raise Unsupported("a loop over a table needs a condition on the rows that it reads")
    if contracts.calls or expected is not None:
        raise Unsupported("a loop with call conditions or an expected result needs a manual proof")
    if not capture.predicate:
        raise Unsupported("expected a loop that answers true or false")
    book, types = inspect(bend, run, source_folder, modules, model)
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 20000))
            return proof(book, types, modules, capture, contracts, supplied_laws)
        except RecursionError as error:
            raise Unsupported("the search for a loop proof reached the recursion limit") from error
        except (IndexError, KeyError, StopIteration, Neutral) as error:
            raise Unsupported(f"the search could not reduce the exported program: {error!r}") from error
        finally:
            sys.setrecursionlimit(limit)


def proof(book, types, modules, capture, contracts, supplied_laws):
    plan = Plan(book, types)
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = ", ".join(params)
    values = tuple(map(var, params))
    exact = Term(".Semantics_3a_Exact")
    inputs = Term("Capture_3a_inputs", values)
    table = query_loops(capture.evidence["functions"])[0][0][0][1]
    budget = Term("Semantics_3a_rows", (var(f"p{table}"),))
    source = lambda policy: Term("Goose_3a_eval", (Term("Capture_3a_tree"), inputs, policy))
    model = Term("Model_3a_run", values)
    allowed = Term("flag", (Term("Goose_3a_eval", (Term("Requires_3a_entry"), inputs, exact)),))
    total = Term(UNLESS, (Term("present", (model,)), Term("Bool.not", (allowed,))))
    same = induct(plan, "same", params, model, Term("Semantics_3a_predicate", (source(exact),)), "Maybe<&2,Bool>", budget)
    answers = induct(plan, "answers", params, total, Term(".True"), "Bool", budget)
    repeat = "".join(f"  +{p} = {p}\n" for p in params)
    law = "Safety.total" if supplied_laws else "L.defined"
    alias = "" if supplied_laws else f"def Safety.total({names}, ok):\n  L.defined({names}, ok)\n\n"
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    entry = f"G.eval(Requires.entry(),C.inputs({names}),S.Exact{{}})"
    script = "\n".join([
        IMPORTS + """import ./Query.bend as Q
import ./Guard.bend as H
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as L
""" + EXTRA + HELPERS, same, answers, f"""
def {law}({names}, ok):
{repeat}  given(M.run({names}),flag({entry}),allows({entry},ok),answers(S.rows(p{table}),{names}))

{alias}def translation({formal}) -> {{M.run({names}) == S.predicate(G.eval(C.tree(),C.inputs({names}),S.Exact{{}})) : Maybe<&2,Bool>}}:
  same(S.rows(p{table}),{names})
""", proof_search.witness(capture, list(params), contracts.scope["entry"]["requires"])])
    if "Target.bend" not in modules:
        return script, None
    pointers = [*capture.record_pointers, *capture.table_pointers]
    given = {**params, **{p: "Nat" for p in pointers}, "m": "Nat"}
    none = Term(".Wasm_3a_NoTrips")
    machine = Term("Wasm_3a_looped", (
        Term("Target_3a_code"), Term("Target_3a_inputs", tuple(map(var, [*params, *pointers]))), var("m"),
        Term("#", (int(modules["Target.bend"].split("W.looped(code(), inputs(")[1].split("), m, ")[1].split("n")[0]),)),
        Term(".Wasm_3a_Trip", (Term(".Succ", (budget,)), none, none)), Term(".Wasm_3a_NoCallee")))
    runs = induct(plan, "runs", given, machine, source(Term(".Semantics_3a_Modulo", (var("m"),))), "S.Value", budget)
    here = ", ".join(given)
    return script, IMPORTS + f"""import ./Target.bend as T
import ./Capture.bend as C
import ./Guard.bend as H

{runs}

def T.execution({here}):
{"".join(f"  +{p} = {p}{chr(10)}" for p in given)}  runs(S.rows(p{table}),{here})
"""
