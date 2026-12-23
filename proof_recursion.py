"""Propose proofs for queries that call themselves.

The source tree, the model and the emitted code each unfold one call at a
time. The nested calls stay closed, so that one level is a finite tree of
tests, and induction on the number of calls joins the levels. Each helper
splits the test that blocks a goal, or replaces a nested call by its reply.
Bend and BendTT check every proposal against the actual interpreters.
"""

import re
import shutil
import sys
import tempfile
from pathlib import Path

import proof_search
from proof_paths import _reduction_lock, replace, terms
from proof_terms import Book, Neutral, Term, Unsupported

ALIASES = {
    "Semantics": "S", "Goose": "G", "Wasm": "W", "Bits": "B", "Signed": "Z", "Model": "M", "Capture": "C",
    "Target": "T", "Recursion": "Rec", "CallResult": "Out", "Requires": "Req",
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
COMPARE = ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32")
TESTS = (
    "Bits_3a_test", "Bits_3a_matches", "Signed_3a_high", "Semantics_3a_safe", "Semantics_3a_product__fits",
    "Semantics_3a_negative__equal", "Semantics_3a_bound__safe", "Semantics_3a_walked",
)
RUN = "Wasm_3a_dispatch__by."
# The types of terms that several goals may share as a definition.
SHARED = {
    "Semantics_3a_cell": "Nat", "Bits_3a_extend": "Nat", "Semantics_3a_row__at": "List<&2,Nat>",
    "Nat.cmp": "Cmp", "Signed_3a_compare": "Cmp", "Signed_3a_compare32": "Cmp",
    "Cmp.is__eq": "Bool", "Cmp.is__lt": "Bool", "Cmp.is__ge": "Bool", "Bool.not": "Bool", "Bool.and": "Bool",
    ".Semantics_3a_Good": "S.Value", "Semantics_3a_choose": "S.Value", "Semantics_3a_seq": "S.Value",
    "Semantics_3a_binary__with": "S.Value", "Semantics_3a_walked": "Bool",
    "Recursion_3a_unless": "Bool", "Recursion_3a_implies": "Bool",
    "Wasm_3a_observe": "S.Value", "CallResult_3a_exact": "S.Value", RUN: "W.Flow", "Wasm_3a_leave": "W.Flow",
    ".Wasm_3a_Record": "W.Slot", ".Wasm_3a_Rows": "W.Slot", ".Wasm_3a_Header": "W.Slot",
    ".Wasm_3a_SetAt": "W.Locals", ".Wasm_3a_Run": "W.Flow", ".Semantics_3a_Route": "S.Route",
    ".Wasm_3a_Step": "W.Code", ".Wasm_3a_Block": "W.Code", ".Wasm_3a_Loop": "W.Code", ".Wasm_3a_Call": "W.Code",
    ".Wasm_3a_IfVoid": "W.Code", ".Wasm_3a_IfElse": "W.Code", ".Wasm_3a_If32": "W.Code", ".Wasm_3a_If64": "W.Code",
}


def var(name):
    return Term("$" + name)


def variables(term):
    return {t.name[1:] for t in terms(term) if t.name.startswith("$")}


def head(term):
    return RUN if term.name.startswith(RUN) else term.name


def call(fn, *args):
    return f"{fn}({', '.join(args)})"


class Text:
    """Print terms, with a definition for each large part that recurs."""

    def __init__(self, params, prefix, local="", types=()):
        self.types = types
        self.params = params
        self.prefix = prefix
        self.local = local
        self.uses = {}
        self.names = {}
        self.definitions = []

    def count(self, term):
        if not term.args or term.name == "#":
            return
        self.uses[term] = self.uses.get(term, 0) + 1
        if self.uses[term] == 1:
            for child in term.args:
                self.count(child)

    def name(self, fn):
        if "_3a_" in fn:
            module, fn = fn.split("_3a_", 1)
            return ALIASES[module] + "." + fn.replace("__", "_")
        return (self.local + fn if fn in (WALK, REPLY) else fn).replace("__", "_")

    def plain(self, term):
        name = term.name
        if name.startswith("$"):
            return name[1:]
        if name == "#":
            return f"{term.args[0]}n"
        if name == ".Succ":
            return "1n+" + self.show(term.args[0])
        if name.startswith("Semantics_3a_apply:"):
            return call("S.apply", "~S." + name.split(":")[1].replace("__", "_"), *map(self.show, term.args))
        if name.startswith(RUN):
            code, flow, m, limit, inner, budget = term.args
            if limit != inner or budget != Term("#", (48,)):
                raise Unsupported("a nested call inside a partial run")
            return call("W.limited", *map(self.show, (code, flow, m, limit)))
        args = ", ".join(map(self.show, term.args))
        if name in self.types:
            return self.name(name)
        if name.startswith("."):
            return f"{self.name(name[1:])}{{{args}}}"
        return f"{self.name(name)}({args})"

    def show(self, term):
        if term in self.names:
            return self.names[term]
        text = self.plain(term)
        kind = SHARED.get(head(term))
        if kind and self.uses.get(term, 0) > 1 and len(text) > 60:
            free = variables(term)
            if free <= set(self.params):
                args = [p for p in self.params if p in free]
                fn = f"{self.prefix}_part{len(self.definitions)}"
                self.definitions.append(
                    f"def {fn}({', '.join(f'+{p}: {self.params[p]}' for p in args)}) -> {kind}:\n  {text}")
                text = call(fn, *args)
        self.names[term] = text
        return text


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


class Search:
    """Split the tests that block an equality until both sides agree."""

    def __init__(self, plan, params, prefix, kind="S.Value", local=""):
        self.plan = plan
        self.book = plan.book
        self.params = dict(params)
        self.base = list(params)
        self.prefix = prefix
        self.kind = kind
        self.text = Text(self.params, prefix, local, plan.book.types)
        self.helpers = []
        self.memo = {}
        self.reduced = {}
        self.told = Hypotheses("told", "")
        self.kept = Hypotheses("kept", "")
        self.fresh = 0
        # The tests on the way to the current goal, for error messages.
        self.path = []
        # Proves the kind of a nested reply, where a proof may use it.
        self.known = None
        # The nested calls of a totality proof, which each need a promise.
        self.asked = None

    def simplify(self, term):
        if term not in self.reduced:
            self.reduced[term] = self.book.quote(self.book.unquote(term))
        return self.reduced[term]

    def goal(self, left, right):
        return f"{{{self.text.show(left)} == {self.text.show(right)} : {self.kind}}}"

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
        return term.name in (*COMPARE, *TESTS)

    def difference(self, left, right):
        """The first part on which two values disagree."""
        while left.name == right.name and left.name.startswith(".") and len(left.args) == len(right.args):
            left, right = next((a, b) for a, b in zip(left.args, right.args) if a != b)
        return left, right

    def helper(self, params, goal, body):
        name = f"{self.prefix}{len(self.helpers)}"
        head = ", ".join(params)
        self.helpers.append(f"def {name}({head}) ->\n  {goal}:\n{body}")
        if sum(map(len, self.helpers)) > 3_000_000 or len(self.helpers) > 1500:
            raise Unsupported("proof generation limit reached")
        return name

    def scope(self, data, body):
        free = set().union(*map(variables, data))
        values = [p for p in self.params if p in self.base or p in free]
        facts = []
        for table in (self.told, self.kept):
            for name, args in table.items():
                if re.search(rf"\b{name}\b", body):
                    facts.append((name, self.fact(table, args)))
        return values, facts

    def fact(self, table, args):
        kind = "Told" if table is self.told else "Kept"
        return call(kind, *self.plan.fact_args(kind, args, self.text, self))

    def prove(self, left, right):
        key = left, right
        if left == right:
            return "{==}"
        if key not in self.memo:
            self.memo[key] = None
            self.memo[key] = self.step(left, right)
        if self.memo[key] is None:
            raise Unsupported("the search repeats a goal")
        return self.memo[key]

    def step(self, left, right):
        a, b = self.difference(left, right)
        for side in (a, b):
            chain = self.chain(side)
            last = chain[-1]
            # Decide where a route leads before asking what follows.
            while last.name == "Semantics_3a_walked" and last.args[5] in self.book.blocked:
                chain = self.chain(last.args[5])
                last = chain[-1]
            if last.name == "Semantics_3a_walked":
                if lemma := {".Semantics_3a_Ended": "over", ".Semantics_3a_Missing": "lost"}.get(last.args[5].name):
                    fact = call(f"Rec.{lemma}", *map(self.text.show, last.args[:5]))
                    return self.rewrite(left, right, last, Term(".True" if lemma == "over" else ".False"), fact)
            if last.name.startswith("$") and self.params[last.name[1:]] == "W.Code":
                return self.returned(left, right, chain)
            if last.name == WALK:
                return self.replied(left, right, last)
            if last.name in COMPARE:
                if pair := self.signs(left, right, last):
                    return self.rewrite(left, right, *pair)
                return self.split(left, right, *self.comparison(left, right, chain))
            if self.is_test(last) or last.name.startswith("$") and self.params[last.name[1:]] == "Bool":
                return self.split(left, right, last, "Bool", (".True", ".False"))
            if last.name == REPLY:
                return self.answer(left, right, last)
        path = " ".join(self.path)
        if self.asked is not None and (a.name, b.name) == (".False", ".True"):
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
        if not any(t == other for side in (left, right) for t in terms(side)):
            return None
        return wide, narrow, f"Link.zero({self.text.show(field)})"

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

    def split(self, left, right, test, kind, cases):
        self.text.count(left)
        self.text.count(right)
        open_ = var("test")
        goal = self.goal(replace(left, test, open_), replace(right, test, open_))
        body = "  match test:\n"
        for case in cases:
            value = Term(case)
            # The routes are in the condition already, so name only its rows.
            shown = "the next rows are allowed" if test.name == "Semantics_3a_walked" else test.pretty()
            self.path.append(f"{shown} = {case[1:]};")
            proof = self.prove(*(self.simplify(replace(x, test, value)) for x in (left, right)))
            self.path.pop()
            body += f"    case {case[1:]}{{}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), f"+test: {kind}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(test))

    def answer(self, left, right, reply):
        """A nested query either faults or has an answer."""
        self.text.count(left)
        self.text.count(right)
        open_ = var("test")
        goal = self.goal(replace(left, reply, open_), replace(right, reply, open_))
        answer = f"a{self.fresh}"
        self.fresh += 1
        self.params[answer] = "Bool"
        body = "  match test:\n"
        for pattern, value in ((f"Some{{+{answer}}}", Term(".Some", (var(answer),))), ("None{}", Term(".None"))):
            proof = self.prove(*(self.simplify(replace(x, reply, value)) for x in (left, right)))
            body += f"    case {pattern}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), f"+test: Maybe<&2,Bool>"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(reply))

    def reply(self, walk):
        """The reply that stands for a nested query in the source."""
        fuel, policy = walk.args[:2]
        args = self.plan.arguments(walk.args[2:])
        reply = Term(REPLY, (fuel, policy, *args))
        return args, reply, Term("Recursion_3a_of", (Term("Recursion_3a_bit", (reply,)),))

    def replied(self, left, right, walk):
        args, _, value = self.reply(walk)
        if self.asked is not None:
            self.asked.name(args)
        fact = self.known(walk, args) if self.known else self.kept.name(args)
        return self.rewrite(left, right, walk, value, fact)

    def returned(self, left, right, chain):
        """Continue the emitted code with the reply of its nested call."""
        observe, *middle, run, _ = chain
        if observe != left or observe.name not in ("Wasm_3a_observe", "CallResult_3a_exact"):
            raise Unsupported(f"a nested call below {observe.name}")
        *blocks, resume = middle
        if resume.name != "Wasm_3a_resume" or not run.name.startswith(RUN):
            raise Unsupported(f"a nested call below {resume.name}")
        todo = []
        for block in reversed(blocks):
            if block.name.startswith(RUN):
                todo.append(f"Rec.Then{{{self.text.show(block.args[0])}}}")
            elif block.name == "Wasm_3a_leave":
                todo.append("Rec.Unblock{}")
            elif block.name == "Wasm_3a_restore":
                todo.append(f"Rec.Keep{{{self.text.show(block.args[0])}}}")
            else:
                raise Unsupported(f"a nested call below {block.name}")
        locals_ = resume.args[1]
        args = self.plan.machine_arguments(run)
        walk = Term(WALK, (var("k"), self.plan.modulo, *self.plan.values(args)))
        _, reply, value = self.reply(walk)
        flow = Term("Recursion_3a_back", (value.args[0], locals_))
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
            body += f"  %{self.known(walk, args)} : {motive}\n"
        root = "True{}" if observe.name == "Wasm_3a_observe" else "False{}"
        body += (f"  Rec.passes({root},[{','.join(todo)}],{show(run)},{show(locals_)},{show(value.args[0])},m,"
                 f"{show(run.args[3])},{show(goal_right)},{fact},{rest})\n")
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
    """The parts of one recursive query that its proofs share."""

    def __init__(self, book, capture, model):
        self.book = book
        book.opaque |= {WALK, REPLY}
        book.fuel, book.nodes = 30_000_000, 60_000_000
        self.model = model
        self.types = {f"p{i}": capture.param_type(t) for i, t in enumerate(capture.parameters)}
        self.names = list(self.types)
        if not capture.predicate:
            raise Unsupported("expected a recursive query that answers true or false")
        self.modulo = Term(".Semantics_3a_Modulo", (var("m"),))
        self.exact = Term(".Semantics_3a_Exact")
        self.tree = book.quote(book.invoke("Capture_3a_tree", ()))
        deep = self.tree.args[0]
        if self.tree.name != ".Goose_3a_Block" or deep.name != ".Goose_3a_LimitedRows":
            raise Unsupported("expected a query bounded by its rows. One with a depth limit needs a handwritten proof")
        self.body = deep.args[2]
        inputs = book.quote(book.invoke("Capture_3a_inputs", tuple(map(var, self.names))))
        self.slots, self.inputs = [], []
        while inputs.name == ".Goose_3a_Bind":
            self.slots.append(inputs.args[0])
            self.inputs.append(inputs.args[1])
            inputs = inputs.args[2]
        # Parameters in the order of a call, which binds the last one outside.
        self.slots.reverse()
        self.inputs.reverse()
        self.values_ = [f"v{i}" for i in range(len(self.slots))]
        self.one_level()
        # One call for each row, and one for the end of the path.
        record, table = deep.args[:2]
        value = self.inputs[self.slots.index(record)]
        calls = self.normal(Term("Semantics_3a_visits", (Term("Semantics_3a_member", (value, table)),)))
        if calls.name != ".Succ":
            raise Unsupported("expected a bound by the rows of a table")
        self.budget = calls.args[0]

    def normal(self, term):
        return self.book.quote(self.book.unquote(term))

    def bound(self, values, rest):
        env = rest
        for slot, value in zip(self.slots, values):
            env = Term(".Goose_3a_Bind", (slot, value, env))
        return env

    def one_level(self):
        """Name the nested calls in one level of the source tree."""
        fuel = Term(".Succ", (var("k"),))
        run = Term("Goose_3a_execute", (Term("Goose_3a_descend", (fuel, Term("#", (0,)), self.body)),
                                        self.bound(map(var, self.values_), var("e")), var("p")))
        level = self.normal(run)
        self.calls, self.scopes = [], []
        self.turn = self.abstracted(level)

    def abstracted(self, term):
        if term.name == "Goose_3a_execute":
            tree, env, _ = term.args
            if tree.name != "Goose_3a_descend" or tree.args[0] != var("k"):
                raise Unsupported("an open tree besides the nested call")
            args = []
            for slot in reversed(self.slots):
                if env.name != ".Goose_3a_Bind" or env.args[0] != slot:
                    raise Unsupported("a nested call binds other names")
                args.append(env.args[1])
                env = env.args[2]
            return self.child(tuple(reversed(args)), env)
        if not term.args or term.name == "#":
            return term
        return Term(term.name, tuple(map(self.abstracted, term.args)))

    def child(self, args, env):
        for nested in args:
            if any(t.name == "Goose_3a_execute" for t in terms(nested)):
                raise Unsupported("a nested call inside the argument of another")
        for i, known in enumerate(self.calls):
            if known == args:
                return var(f"c{i}")
        self.calls.append(args)
        self.scopes.append(env)
        return var(f"c{len(self.calls) - 1}")

    # A nested call evaluates its arguments before its body, so the
    # abstract call also stands for those tests.
    def level(self, fuel, policy, values):
        """One level of the query, with its nested calls closed."""
        term = self.sequence(self.turn)
        for i, args in enumerate(self.calls):
            nested = Term(WALK, (var("fuel"), var("p"), *args))
            if fuel == Term("#", (0,)):
                nested = self.entered(Term(".Semantics_3a_Fault"), args)
            term = replace(term, var(f"c{i}"), nested)
        found = dict(zip(self.values_, values), fuel=fuel, p=policy)
        return substitute(self.entered(term, map(var, self.values_)), found)

    def entered(self, term, args):
        for value in reversed(list(args)):
            term = Term("Semantics_3a_seq", (value, term))
        return term

    def sequence(self, term):
        """Drop the tests of the arguments around each abstract call."""
        for i, args in enumerate(self.calls):
            term = replace(term, self.entered(var(f"c{i}"), args), var(f"c{i}"))
        return term

    def values(self, args):
        return [substitute(v, dict(zip(self.names, args))) for v in self.inputs]

    def arguments(self, values):
        """Read the parameters of a nested call from its source values."""
        found = {}
        if not all(same(a, b, found) for a, b in zip(self.inputs, values)):
            raise Unsupported("a nested call passes other values: "
                              + ", ".join(v.pretty()[:200] for v in values))
        return tuple(found[n] for n in self.names)

    def machine(self, pointers, arity):
        self.pointers = pointers
        self.arity = arity
        self.code = self.book.quote(self.book.invoke("Target_3a_code", ()))
        self.recursion = self.book.quote(self.book.invoke("Target_3a_recursion", ()))
        self.locals = self.book.quote(self.book.invoke("Target_3a_inputs", tuple(map(var, [*self.names, *pointers]))))
        slots, rest = [], self.locals
        while rest.name == ".Wasm_3a_SetAt":
            slots.append(rest.args[:2])
            rest = rest.args[2]
        for index, slot in sorted(slots, key=lambda s: -s[0].args[0]):
            rest = Term(".Wasm_3a_SetAt", (index, slot, rest))
        self.nested = rest
        self.passed = [*self.names, *pointers]
        self.linked = self.normal(Term("Wasm_3a_relink__as", (
            self.code, self.recursion, Term("#", (arity,)), var("kc"), Term("#", (1,)))))

    def run(self, locals_):
        return Term("Wasm_3a_limited", (self.linked, self.started(locals_), var("m"), Term("#", (1,))))

    def started(self, locals_):
        plain = Term(".Wasm_3a_Plain", (Term(".Wasm_3a_Saved"),))
        return Term(".Wasm_3a_Run", (locals_, Term(".Wasm_3a_EmptyStack"), plain))

    def machine_arguments(self, run):
        found = {}
        if not same(self.started(self.nested), run.args[1], found):
            raise Unsupported("a nested call starts from other locals: " + run.args[1].pretty()[:600])
        for pointer in self.pointers:
            if found.setdefault(pointer, var(pointer)) != var(pointer):
                raise Unsupported("a nested call passes another record")
        return tuple(found[n] for n in self.names)

    def is_flow(self, term):
        return term.name.startswith(RUN) or term.name in (
            "Wasm_3a_leave", "Wasm_3a_restore", "Wasm_3a_resume", "Wasm_3a_finish")

    def fact_args(self, kind, args, text, search):
        shown = [text.show(a) for a in args]
        if kind == "Told":
            return ["kc", "k", *shown, *self.pointers, "m"]
        return ["k", text.show(search.policy), *shown]


def substitute(term, values):
    if term.name.startswith("$"):
        return values.get(term.name[1:], term)
    if not term.args or term.name == "#":
        return term
    return Term(term.name, tuple(substitute(a, values) for a in term.args))


def binders(params):
    return ", ".join(f"+{n}: {t}" for n, t in params.items())


def source(plan, policy_checks):
    """The query as a recursive function, and its agreement with both captures."""
    text = Text({}, "", types=plan.book.types)
    show = text.show
    vs = plan.values_
    formal = ", ".join(f"+{v}: S.Value" for v in vs)
    here = ", ".join(vs)
    calls = [", ".join(map(show, args)) for args in plan.calls]
    names = [f"c{i}" for i in range(len(calls))]
    opened = lambda values: ", ".join(values)
    out = [f"""def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{{G.LimitedRows{{_,_,x}}}}: x
    case _: G.Abort{{}}

def body() -> G.Expr:
  strip(C.tree())

# The captured tree with a number of nested calls.
def source(n: Nat, p: S.Policy, {formal}, e: G.Env) -> S.Value:
  {show(plan.entered(var("run"), map(var, vs))).replace("run", "G.execute(G.descend(n,0n,body())," + show(plan.bound(map(var, vs), var("e"))) + ",p)")}

# One level of the query, given the values of its nested calls.
def turn({opened(["+p: S.Policy", formal, *(f"+{c}: S.Value" for c in names)])}) -> S.Value:
  {show(plan.entered(plan.sequence(plan.turn), map(var, vs)))}

def walk(n: Nat, +p: S.Policy, {formal}) -> S.Value:
  match n:
    case 0n: {show(plan.entered(Term(".Semantics_3a_Fault"), map(var, vs)))}
    case 1n+ +k: turn({opened(["p", here, *(f"walk(k,p,{c})" for c in calls)])})
"""]

    def agree(name, params, left, step, policy, calls):
        steps = []
        for i, c in enumerate(calls):
            done = [step(j) for j in range(i)]
            todo = [f"walk(k,{policy},{calls[j]})" for j in range(i + 1, len(calls))]
            motive = f"{{{left('1n+k')} == turn({opened([policy, here, *done, '_', *todo])}) : S.Value}}"
            steps.append(f"      %{name}({step(i).split('(', 1)[1]} : {motive}\n")
        return (f"def {name}({params}) -> {{{left('n')} == walk(n,{policy},{here}) : S.Value}}:\n"
                f"  match n:\n    case 0n: {{==}}\n    case 1n+ +k:\n" + "".join(steps) + "      {==}\n")

    scopes = [show(s) for s in plan.scopes]
    out.append("# Names that a level binds do not reach the nested calls.\n" + agree(
        "captured", f"n: Nat, +p: S.Policy, {formal}, +e: G.Env", lambda n: f"source({n},p,{here},e)",
        lambda i: f"source(k,p,{calls[i]},{scopes[i]})", "p", calls))
    model = plan.model
    exact = [re.sub(r"\bp\b", "S.Exact{}", c) for c in calls]
    out.append(agree("modelled", f"n: Nat, {formal}", lambda n: f"M.{model}({n},{here})",
                     lambda i: f"M.{model}(k,{exact[i]})", "S.Exact{}", exact))
    ps = binders(plan.types)
    out.append(f"""# A nested call faults or has an answer.
def reply(+n: Nat, +p: S.Policy, {ps}) -> Maybe<&2,Bool>:
  S.predicate(walk(n,p,{", ".join(map(show, plan.inputs))}))

def Kept(+n: Nat, +p: S.Policy, {ps}) -> Data:
  {{Rec.of(Rec.bit(reply(n,p,{", ".join(plan.names)}))) == walk(n,p,{", ".join(map(show, plan.inputs))}) : S.Value}}
""")
    for name, policy, extra in policy_checks:
        out.append(kinds(plan, name, policy, extra))
    return "\n".join(out)


def kinds(plan, name, policy, extra):
    """Every answer of the query has the kind that the model reads."""
    params = {"k": "Nat", **extra, **plan.types}
    check = Search(plan, params, name + "_kind", "Bool")
    check.policy = policy
    level = plan.level(var("k"), policy, plan.inputs)
    goal = Term("Recursion_3a_is__bit", (level,))
    proof = check.prove(check.simplify(goal), Term(".True"))
    facts = [(n, check.fact(check.kept, args)) for n, args in check.kept.items()]
    show = check.text.show
    names = plan.names
    more = "".join(e + "," for e in extra)
    walk = lambda n, args: f"walk({n},{show(policy)},{', '.join(show(v) for v in plan.values(args))})"
    here = tuple(map(var, names))
    ih = [f"Rec.kept_bit({walk('k', args)},{name}_has(k,{more}{','.join(map(show, args))}))"
          for _, args in check.kept.items()]
    header = binders({**extra, **plan.types})
    return "\n\n".join([*check.text.definitions, *check.helpers, f"""def {name}_level({", ".join(check.binders(params, facts))}) ->
  Rec.Yes(Rec.is_bit({walk("1n+k", here)})):
  {proof}

def {name}_has(n: Nat, {header}) -> Rec.Yes(Rec.is_bit({walk("n", here)})):
  match n:
    case 0n: {{==}}
    case 1n+ +k: {name}_level({", ".join([*params, *ih])})

def {name}(+n: Nat, {header}) -> Kept(n,{show(policy)},{", ".join(names)}):
  Rec.kept_bit({walk("n", here)},{name}_has(n,{more}{",".join(names)}))
"""])


def execution(plan):
    """The emitted code of one level, for the entry and for a nested call."""
    out = []
    pointers = {p: "Nat" for p in plan.pointers}
    params = {"kc": "W.Code", "k": "Nat", **plan.types, **pointers, "m": "Nat"}
    here = list(plan.types)
    inputs = ", ".join(plan.passed)
    formal = binders({**plan.types, **pointers})
    first = Text({}, "", types=plan.book.types)
    out.append(f"""def linked(+kc: W.Code) -> W.Code:
  W.relink_as(T.code(),T.recursion(),{plan.arity}n,kc,1n)

def child(n: Nat) -> W.Code:
  W.descend_as(n,1n,T.recursion(),{plan.arity}n,T.code())

# The locals of a nested call. The entry binds the same ones in another order.
def nested_inputs({formal}) -> W.Locals:
  {first.show(plan.nested)}

def started(+ls: W.Locals) -> W.Flow:
  W.Run{{ls,W.EmptyStack{{}},W.Plain{{W.Saved{{}}}}}}

def Told(+kc: W.Code, +k: Nat, {formal}, +m: Nat) -> Data:
  {{Out.exact(W.limited(kc,started(nested_inputs({inputs})),m,1n)) == Rec.of(Rec.bit(User.reply(k,S.Modulo{{m}},{", ".join(here)}))) : S.Value}}
""")
    seen = {}
    walk = lambda n: f"User.walk({n},S.Modulo{{m}},{', '.join(first.show(v) for v in plan.inputs)})"
    for name, observe, locals_, text in (
            ("inner", "CallResult_3a_exact", plan.nested, f"nested_inputs({inputs})"),
            ("outer", "Wasm_3a_observe", plan.locals, f"T.inputs({inputs})")):
        search = Search(plan, params, name, local="User.")
        search.policy = plan.modulo
        search.known = lambda walk, args, search=search: call(
            "User.replied", "k", "m", *map(search.text.show, args))
        left = search.simplify(Term(observe, (plan.run(locals_),)))
        right = search.simplify(plan.level(var("k"), plan.modulo, plan.inputs))
        proof = search.prove(left, right)
        facts = [(n, search.fact(search.told, args)) for n, args in search.told.items()]
        seen[name] = [args for _, args in search.told.items()], search
        fn = "Out.exact" if name == "inner" else "W.observe"
        out += [*search.text.definitions, *search.helpers, f"""def {name}_level({", ".join(search.binders(params, facts))}) ->
  {{{fn}(W.limited(linked(kc),started({text}),m,1n)) == {walk("1n+k")} : S.Value}}:
  {proof}
"""]
    asked, search = seen["inner"]
    nest = lambda n, args, search: call("nested", n, *map(search.text.show, args), *plan.pointers, "m")
    ih = [nest("k", args, search) for args in asked]
    top = [nest("n", args, seen["outer"][1]) for args in seen["outer"][0]]
    out.append(f"""def nested(n: Nat, {formal}, +m: Nat) -> Told(child(n),n,{inputs},m):
  match n:
    case 0n: {{==}}
    case 1n+ +k:
      %Equal.sym(S.Value,Rec.of(Rec.bit(User.reply(1n+k,S.Modulo{{m}},{", ".join(here)}))),{walk("1n+k")},User.replied(1n+k,m,{", ".join(here)})) :
        {{Out.exact(W.limited(child(1n+k),started(nested_inputs({inputs})),m,1n)) == _ : S.Value}}
      inner_level({", ".join(["child(k)", "k", inputs, "m", *ih])})

def T.execution({inputs}, m):
{"".join(f"  +{p} = {p}{chr(10)}" for p in [*plan.passed, "m"])}  +n = {first.show(plan.budget)}
  %Equal.sym(S.Value,User.source(1n+n,S.Modulo{{m}},{", ".join(first.show(v) for v in plan.inputs)},G.EmptyEnv{{}}),{walk("1n+n")},
    User.captured(1n+n,S.Modulo{{m}},{", ".join(first.show(v) for v in plan.inputs)},G.EmptyEnv{{}})) :
    {{W.observe(W.limited(linked(child(n)),started(T.inputs({inputs})),m,1n)) == _ : S.Value}}
  outer_level({", ".join(["child(n)", "n", inputs, "m", *top])})
""")
    return "\n\n".join(out)


def totality(plan, entry, supplied_laws=False):
    """Every call that the entry condition allows has an answer."""
    text = Text({}, "", types=plan.book.types)
    show = text.show
    walked = [t for t in terms(entry) if t.name == "Semantics_3a_walked"]
    if entry.name != ".Semantics_3a_Good" or entry.args[0].name != ".Semantics_3a_Bit" or not walked:
        raise Unsupported("expected a single `ends` as the entry condition")
    condition = walked[0]
    if entry.args[0].args[0] != condition:
        raise Unsupported("expected a single `ends` as the entry condition")
    routes = condition.args[3]
    allowed = lambda n, args: substitute(Term(condition.name, (condition.args[0], n, *condition.args[2:])), dict(zip(plan.names, args)))
    answered = lambda n, args: Term("Recursion_3a_answered", (Term(WALK, (n, plan.exact, *plan.values(args))),))
    promise = lambda k, n, args: Term("Recursion_3a_implies", (allowed(k, args), answered(n, args)))
    here = tuple(map(var, plan.names))
    formal = binders(plan.types)
    out = [f"""def allowed(+n: Nat, {formal}) -> Bool:
  {show(allowed(var("n"), here))}

def served(+k: Nat, +n: Nat, {formal}) -> Bool:
  Rec.implies(allowed(k,{", ".join(plan.names)}),{show(answered(var("n"), here))})
"""]
    texts = {}
    for name, start in (("last", False), ("next", True)):
        params = {"k": "Nat", "n1": "Nat", **plan.types} if start else dict(plan.types)
        # The number of nested calls stays closed, and only the rows that
        # the condition visits follow the induction.
        fuel = var("n1") if start else Term("#", (0,))
        level = Term("Recursion_3a_answered", (plan.level(fuel, plan.exact, plan.inputs),))
        rows = Term(".Succ", (var("k"),)) if start else Term("#", (0,))
        goal = Term("Recursion_3a_implies", (allowed(rows, here), level))
        calls = []
        while True:
            search = Search(plan, params, name, "Bool")
            search.policy = plan.exact
            search.known = lambda walk, args, search=search: call("answers", search.text.show(walk.args[0]), *map(search.text.show, args))
            search.asked = Hypotheses("", "")
            left = Term(".False")
            for args in reversed(calls):
                left = Term("Recursion_3a_unless", (Term("Bool.not", (promise(var("k"), fuel, args),)), left))
            left = Term("Recursion_3a_unless", (goal, left))
            try:
                proof = search.prove(search.simplify(left), Term(".True"))
                break
            except Unsupported:
                more = [args for args in search.asked.found if args not in calls]
                if not start or not more:
                    raise
                calls += more
        texts[name] = calls, search
        rest = ["False{}"]
        shows = search.text.show
        served = [f"served(k,n1,{','.join(map(shows, args))})" for args in calls]
        for s in reversed(served):
            rest.insert(0, f"Rec.unless(Bool.not({s}),{rest[0]})")
        whole = f"served({'1n+k,1n+n1' if start else '0n,1n'},{','.join(plan.names)})"
        out += [*search.text.definitions, *search.helpers]
        out.append(f"""def {name}_level({", ".join(search.binders(params, []))}) -> Rec.Yes(Rec.unless({whole},{rest[0]})):
  {proof}
""")
        texts[name] = calls, served, rest, whole, shows
    calls, served, rest, whole, shows = texts["next"]
    body = f"next_level(k,1n+k,{','.join(plan.names)})"
    whole = whole.replace("1n+n1", "2n+k")
    fix = lambda s: re.sub(r"\bn1\b", "1n+k", s)
    for i, args in enumerate(calls):
        body = f"Rec.trust({whole},{fix(served[i])},{fix(rest[i + 1])},total(k,{','.join(map(shows, args))}),\n        {body})"
    names = ", ".join(plan.names)
    law = "Safety.total" if supplied_laws else "L.defined"
    alias = "" if supplied_laws else f"def Safety.total({names}, ok):\n  L.defined({names}, ok)\n\n"
    out.append(f"""def total(n: Nat, {formal}) -> Rec.Yes(served(n,1n+n,{names})):
  match n:
    case 0n: Rec.settled(served(0n,1n,{names}),last_level({names}))
    case 1n+ +k: Rec.settled({whole},{body})

def {law}({names}, ok):
{"".join(f"  +{p} = {p}{chr(10)}" for p in plan.names)}  +n = {show(plan.budget)}
  %Equal.sym(S.Value,M.{plan.model}(1n+n,{", ".join(show(v) for v in plan.inputs)}),walk(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)}),
    modelled(1n+n,{", ".join(show(v) for v in plan.inputs)})) : (&a: Bool -> {{S.predicate(_) == Some{{a}} : Maybe<&2,Bool>}})
  Rec.given_bit(walk(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)}),answers_has(1n+n,{names}),
    Rec.meant(allowed(n,{names}),Rec.answered(walk(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)})),
      Rec.holds(allowed(n,{names}),ok),total(n,{names})))

{alias}def translation({formal}) -> {{M.run({names}) == S.predicate(G.eval(C.tree(),C.inputs({names}),S.Exact{{}})) : Maybe<&2,Bool>}}:
  +n = {show(plan.budget)}
  %Equal.sym(S.Value,M.{plan.model}(1n+n,{", ".join(show(v) for v in plan.inputs)}),walk(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)}),
    modelled(1n+n,{", ".join(show(v) for v in plan.inputs)})) :
    {{S.predicate(_) == S.predicate(source(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)},G.EmptyEnv{{}})) : Maybe<&2,Bool>}}
  %Equal.sym(S.Value,source(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)},G.EmptyEnv{{}}),walk(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)}),
    captured(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)},G.EmptyEnv{{}})) :
    {{S.predicate(walk(1n+n,S.Exact{{}},{", ".join(show(v) for v in plan.inputs)})) == S.predicate(_) : Maybe<&2,Bool>}}
  {{==}}
""")
    return "\n\n".join(out)


def inspect(bend, run, source_folder, modules):
    """Export the computational terms of the captures and the emitted code."""
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        wanted = [f"{module}.bend" for module in (*ALIASES, "Contracts")]
        for name in wanted:
            if (source_folder / name).is_file() and not (folder / name).exists():
                shutil.copyfile(source_folder / name, folder / name)
                wanted += re.findall(r"^import\s+\./(\w+\.bend)", (folder / name).read_text(), re.M)
        for name in ("Capture", "Requires"):
            if f"{name}.bend" in modules:
                (folder / f"{name}.bend").write_text(modules[f"{name}.bend"])
        if "Target.bend" in modules:
            code = re.findall(
                r"^def (?:(?:code|recursion|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|return\d+|inputs)"
                r"\(.*\n(?:  .*\n)+", modules["Target.bend"], re.MULTILINE)
            (folder / "Target.bend").write_text(
                "import Base\nimport ./Wasm.bend as W\nimport ./Semantics.bend as S\n\n" + "\n".join(code))
        aliases = {a: b for a, b in ALIASES.items() if (folder / f"{a}.bend").exists()}
        (folder / "Inspect.bend").write_text(
            "import Base\n" + "".join(f"import ./{module}.bend as {alias}\n" for module, alias in aliases.items()))
        run(bend, "Inspect.bend", "-o", "Inspect.bendtt", cwd=folder)
        return Book((folder / "Inspect.bendtt").read_text())


def eligible(capture):
    return "deep" in capture.evidence["functions"][0]


def propose(bend, run, source_folder, modules, model, capture, contracts, expected, supplied_laws=False):
    """Write PROOF.bend and BACKEND.bend for a recursive query."""
    if not contracts or not contracts.entry:
        raise Unsupported("a recursive query needs a condition on the rows that it visits")
    if contracts.calls or expected is not None:
        raise Unsupported("a recursive query with call conditions or an expected result needs a manual proof")
    book = inspect(bend, run, source_folder, modules)
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 20000))
            return proof(book, modules, model, capture, contracts, supplied_laws)
        except RecursionError as error:
            raise Unsupported("the search for a recursive proof reached the recursion limit") from error
        except (IndexError, KeyError, StopIteration, Neutral) as error:
            raise Unsupported("the search could not reduce the exported program") from error
        finally:
            sys.setrecursionlimit(limit)


def proof(book, modules, model, capture, contracts, supplied_laws):
    plan = Plan(book, capture, re.search(r"^def (deep\d+)\(", model, re.M)[1])
    condition = plan.normal(Term("Goose_3a_eval", (
        Term("Requires_3a_entry"), Term("Capture_3a_inputs", tuple(map(var, plan.names))), plan.exact)))
    script = "\n".join([
        IMPORTS + """import ./Query.bend as Q
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as L
""",
        source(plan, [("replied", plan.modulo, {"m": "Nat"}), ("answers", plan.exact, {})]),
        totality(plan, condition, supplied_laws),
        proof_search.witness(capture, plan.names, contracts.scope["entry"]["requires"])])
    if "Target.bend" not in modules:
        return script, None
    plan.machine([*capture.record_pointers, *capture.table_pointers], len(capture.evidence["functions"][0]["params"]))
    return script, IMPORTS + "import ./Target.bend as T\nimport ./PROOF.bend as User\n\n" + execution(plan)
