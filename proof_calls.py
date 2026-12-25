"""Use a recursive query as one step in the proof of a caller with loops.

The query keeps the proofs of proof_recursion.py: a call faults or has an
answer, which is the same in the source tree, in the model and in the emitted
code. Here they are written for the record and the tables of the caller. The
search for the caller's proof then only sees the reply of each call.
"""

import re

import proof_recursion
from proof_paths import replace, terms
from proof_recursion import REPLY, RUN, Text, call, rests, var
from proof_terms import Term, Unsupported
from trusted.contracts import render

HERE = "called"
# The reply of a call with the number of calls and rounds of its caller.
ANSWER = f"{REPLY}__of__{HERE}"
# The modules that the proofs about the callee need.
SOURCE = "import ./Requires.bend as Req\nimport ./Contracts.bend as K\nimport ./Marks.bend as Marks\nimport ./Cursor32.bend as D\n"
MACHINE = "import ./Marks.bend as Marks\nimport ./LoopedCall.bend as Nested\nimport ./PROOF.bend as User\n"
TRUE, FALSE = Term(".True"), Term(".False")


def eligible(capture):
    return any("deep" in f for f in capture.evidence["functions"][1:])


class View:
    """The callee as a query of its own, below the record of its caller."""

    predicate = True

    def __init__(self, capture, function):
        shared = len(capture.fields)
        self.capture = capture
        self.function = function
        self.shared = shared
        values = function["params"][1:]
        if len(capture.records) != 1 or capture.record_positions[0] != 0 or any(t != 5 for t in values):
            raise Unsupported("a call of a recursive query with other arguments than a record and i64 values")
        self.parameters = [*capture.parameters[:shared], *values]

    def param_type(self, i):
        return self.capture.param_type(i) if i < self.shared else "Nat"

    def modules(self, modules, index, condition):
        """The captures and the emitted code of the callee alone."""
        names = [f"p{i}" for i in range(len(self.parameters))]
        params = ", ".join(f"{n}: {self.param_type(i)}" for i, n in enumerate(names))
        record = self.capture.record_input(self.capture.records[0], 0)
        env = f"G.Bind{{{self.function['slots'][0]}n, {record}, G.EmptyEnv{{}}}}"
        for slot, name in zip(self.function["slots"][1:], names[self.shared:]):
            env = f"G.Bind{{{slot}n, S.word({name}), {env}}}"
        source = modules["Capture.bend"].split("\ndef tree()")[0]
        found = {
            "Capture.bend": f"{source}\ndef tree() -> G.Expr:\n  body{index}()\n\ndef inputs({params}) -> G.Env:\n  {env}\n",
            "Requires.bend": f"""import Base
import ./Goose.bend as G
import ./Semantics.bend as S

def entry() -> G.Expr:
  {render(condition)}
"""}
        if "Target.bend" in modules:
            target = modules["Target.bend"]
            root = re.search(r"^def target(\d+)", target, re.M)[1]
            head, body = re.search(r"^def inputs\((.*)\) -> W\.Locals:\n  (.*)", target, re.M).groups()
            pointers = [p for p in re.findall(r"(\w+): ", head) if p not in {f"p{i}" for i in range(len(self.capture.parameters))}]
            locals_ = re.search(r"W\.SetAt\{0n, (W\.Record\{.*\}), W\.BaseLocals\{\}\}", body)[1]
            chain = f"W.SetAt{{0n, {locals_}, W.BaseLocals{{}}}}"
            for i, name in enumerate(names[self.shared:]):
                chain = f"W.SetAt{{{i + 1}n, W.Long{{{name}}}, {chain}}}"
            code = target.split("\ndef code()")[0]
            found["Target.bend"] = f"""{code}
def code() -> W.Code:
  callee{root}()

def recursion() -> W.Immediate:
  {re.search(rf"^def target{root}\(.*\n  (.*)", target, re.M)[1]}

def inputs({params}, {", ".join(p + ": Nat" for p in pointers)}) -> W.Locals:
  {chain}
"""
            self.root, self.pointers = root, pointers
        return found


def granted(entry, types):
    """The parts of an entry condition, and how the condition `ok` shows them."""
    show = Text({}, "", types=types).show
    parts = proof_recursion.conjuncts(entry) if entry else []
    if not parts:
        return {}, []
    after = [f"S.bit({show(parts[-1])})"]
    for part in reversed(parts[:-1]):
        after.insert(0, f"S.choose(S.bit({show(part)}),{after[0]},S.bit(False{{}}))")
    given, held, whole = {}, [], "ok"
    for i, part in enumerate(parts):
        text = show(part)
        if i < len(parts) - 1:
            fact = f"Rec.first_part({text},{after[i + 1]},{whole})"
            whole = f"Rec.last_part({text},{after[i + 1]},{whole})"
        else:
            fact = f"Rec.holds({text},{whole})"
        given[part] = f"given{i}"
        held.append(f"Equal.sym(Bool,{text},True{{}},{fact})")
    return given, held


class Callee:
    """The proofs about one recursive query, and how they name its reply."""

    def __init__(self, bend, run, source_folder, modules, model, capture, contracts):
        found = [f for f in capture.evidence["functions"][1:] if "deep" in f]
        if len(found) != 1 or "marks" not in found[0]["deep"]:
            raise Unsupported("calls of more than one recursive query, or of one that marks no rows, need a manual proof")
        self.function = found[0]
        self.index = found[0]["index"]
        rules, condition = contracts.calls if contracts else None, None
        while rules and rules[0] != "K.NoChecks":
            if rules[0] == "K.CheckEntry" and rules[1] == self.index:
                condition = rules[2]
            else:
                raise Unsupported("a condition of another call needs a manual proof")
            rules = rules[3]
        if condition is None:
            raise Unsupported("the call of a recursive query needs its condition, checked on entry")
        self.view = View(capture, self.function)
        parts = self.view.modules(modules, self.index, condition)
        self.book = proof_recursion.inspect(bend, run, source_folder, parts, model, True)
        self.plan = proof_recursion.Plan(self.book, self.view, f"deep{self.index}", within=48)
        self.plan.marks = True
        listed = re.search(rf"^def deep{self.index}\((.*)\) -> S\.Value:$", model, re.M)[1]
        self.plan.match_model(listed.count("S.Value"))
        self.model = f"Model_3a_fn{self.function['root']}"
        self.opaque = {self.model, ANSWER, "Wasm_3a_descend__as"}
        self.condition = self.plan.normal(Term("Goose_3a_eval", (
            Term("Requires_3a_entry"), Term("Capture_3a_inputs", tuple(map(var, self.plan.names))), self.plan.exact)))
        if "Target.bend" in modules:
            self.plan.machine(self.view.pointers, len(self.function["params"]))
        for _ in range(40):
            try:
                self.source, self.machine = self.written("Target.bend" in modules)
                return
            except proof_recursion.Restart:
                continue
        raise Unsupported("the state of a loop does not settle")

    def written(self, compiled):
        plan = self.plan
        text = proof_recursion.source(plan, [("replied", plan.modulo, {"m": "Nat"}), ("answers", plan.exact, {})])
        text += "\n" + proof_recursion.totality(plan, self.condition)
        names = set(re.findall(r"^def (\w+)", text, re.M))
        source = re.sub(rf"(?<![\w.+])({'|'.join(sorted(names))})(?=\()", rf"\1_{HERE}", text)
        source += self.agreements()
        if not compiled:
            return source, None
        text = proof_recursion.execution(plan)
        text = re.sub(rf"\bUser\.({'|'.join(sorted(names))})(?=\()", rf"User.\1_{HERE}", text)
        names = set(re.findall(r"^def (\w+)", text, re.M))
        text = re.sub(rf"(?<![\w.+])({'|'.join(sorted(names))})(?=\()", rf"\1_{HERE}", text)
        text += self.ran()
        return source, text.replace("T.code()", f"T.callee{self.view.root}()").replace("T.recursion()", f"T.target{self.view.root}()")

    def agreements(self):
        """What the source tree and the model give for a call, and when it answers."""
        plan = self.plan
        show = Text({}, "", types=plan.book.types).show
        formal, names = proof_recursion.binders(plan.types), ", ".join(plan.names)
        rows = show(plan.budget)
        values = ", ".join(map(show, plan.inputs))
        zeros = ", ".join(["0n"] * len([c for c in plan.cursors if c in plan.cursors_of(0)]))
        setup = f"  +n = {rows}\n  +all = Rec.more(n)\n"
        walk = lambda policy: f"walk_{HERE}(1n+n, 1n, 0n, all, {policy}, S.Fault{{}}, {values})"
        reply = lambda policy: f"Rec.of(Rec.bit(reply_of_{HERE}({policy}, {names})))"
        out = [f"""
def reply_of_{HERE}(+p: S.Policy, {formal}) -> Maybe<&2,Bool>:
  reply_{HERE}(1n+{rows}, 1n+{rows}, p, {names})

def by_model_{HERE}({formal}) -> {{{reply("S.Exact{}")} == M.fn{self.function["root"]}({values}) : S.Value}}:
{setup}  +model = M.fn{self.function["root"]}({values})
  Equal.trans(S.Value,{reply("S.Exact{}")},{walk("S.Exact{}")},model,answers_{HERE}(1n+n, all, {names}),
    Equal.sym(S.Value,model,{walk("S.Exact{}")},modelled_{HERE}(1n+n, 1n, 0n, S.Fault{{}}, {values})))
"""]
        for name, extra, policy, fact in (
                ("by_tree", "", "S.Exact{}", f"answers_{HERE}(1n+n, all, {names})"),
                ("by_residue", "+m: Nat, ", "S.Modulo{m}", f"replied_{HERE}(1n+n, all, m, {names})")):
            source = f"source_{HERE}(1n+n, all, {policy}, {values}, e)"
            out.append(f"""def {name}_plain_{HERE}({extra}{formal}, +e: G.Env) -> {{{reply(policy)} == source_{HERE}(1n+{rows}, 1n+{rows}, {policy}, {values}, e) : S.Value}}:
{setup}  Equal.trans(S.Value,{reply(policy)},{walk(policy)},{source},{fact},
    Equal.sym(S.Value,{source},{walk(policy)},captured_{HERE}(1n+n, 0n, 0n, all, {policy}, S.Fault{{}}, {values}, e)))
""")
            arguments = ("m, " if extra else "") + names
            env = "e"
            for slot, value in zip(plan.slots, plan.inputs):
                env = f"G.Bind{{{slot.args[0]}n, {show(value)}, {env}}}"
            run = lambda tree: f"{{{reply(policy)} == G.execute({tree}, {env}, {policy}) : S.Value}}"
            out.append(f"""def {name}_{HERE}({extra}{formal}, +e: G.Env, +query: G.Expr, +whole: {self.whole()}) ->
  {run("query")}:
  %Equal.sym(G.Expr,query,tree_{HERE}(1n+{rows}, 1n+{rows}),whole) : {run("_")}
  {name}_plain_{HERE}({arguments}, e)
""")
        out.append(f"""def shown_{HERE}(+r: Maybe<&2,Bool>, ok: (&b: Bool -> {{r == Some{{b}} : Maybe<&2,Bool>}})) -> Rec.Yes(present(r)):
  (+b,e) = ok
  %Equal.sym(Maybe<&2,Bool>,r,Some{{b}},e) : Rec.Yes(present(_))
  {{==}}

def sure_{HERE}({formal}, +ok: Rec.Yes(Marks.granted({show(self.condition)}))) -> Rec.Yes(present(reply_of_{HERE}(S.Exact{{}}, {names}))):
{setup}  shown_{HERE}(reply_of_{HERE}(S.Exact{{}}, {names}),
    Rec.given_bit({walk("S.Exact{}")},answers_has_{HERE}(1n+n, 1n, 0n, all, {names}, {zeros}),allowed_{HERE}({names}, ok)))
""")
        return "\n".join(out)

    def whole(self, local=""):
        """The type of the fact that a caller's variable is the tree of the query with its nested calls."""
        rows = Text({}, "", types=self.plan.book.types).show(self.plan.budget)
        return f"{{query == {local}tree_{HERE}(1n+{rows}, 1n+{rows}) : G.Expr}}"

    def tree(self, sides):
        """The tree of the query inside a caller's program, if it is there."""
        loops = {t for side in sides for t in terms(side) if t.name == "Goose_3a_descend"}
        found = [t for t in loops if any(x.name == ".Goose_3a_Call" for x in terms(t))
                 and not any(x is not t and x != t and x.name == "Goose_3a_descend" for x in terms(t))]
        if len(found) > 1:
            raise Unsupported("the query has two trees")
        return found[0] if found else None

    def ran(self):
        """What the emitted code of the callee gives for a call."""
        plan = self.plan
        plain = Text({}, "", "User.", plan.book.types).show
        rows = plain(plan.budget)
        passed = ", ".join(plan.passed)
        formal = proof_recursion.binders({**plan.types, **{p: "Nat" for p in plan.pointers}})
        zeros = ", ".join(["0n"] * len([c for c in plan.cursors if c in plan.cursors_of(0)]))
        run = plan.runs(f"child_{HERE}(1n+{rows}, 1n+{rows})", f"started_{HERE}(nested_inputs_{HERE}({passed}))")
        return f"""

def ran_{HERE}({formal}, +m: Nat) ->
  {{Out.exact({run}) == Rec.of(Rec.bit(User.reply_of_{HERE}(S.Modulo{{m}}, {", ".join(plan.names)}))) : S.Value}}:
  nested_{HERE}(1n+{rows}, 0n, 0n, 1n+{rows}, {passed}, {zeros}, W.BaseLocals{{}}, m, {{==}})
"""

    def budgets(self):
        """The calls of the query and the rounds in each, as in the statement of the theorem."""
        rows = Term(".Succ", (self.plan.budget,))
        query = Term(".Wasm_3a_Query", (Term(f"Target_3a_target{self.view.root}"), Term("#", (self.plan.arity,)), rows))
        return Term(".Con", (query, Term(".Nil"))), Term(".Succ", (self.plan.visits,))

    def granted(self, entry):
        """The parts of the caller's condition, and how the entry shows them."""
        given, held = granted(entry, self.book.types)
        if not given:
            raise Unsupported("the condition must include the one of the recursive query it calls")
        return given, held

    def step(self, search, left, right):
        """The next step of a caller's proof, if it is about a call of the query."""
        chains = [search.chain(side) for side in search.difference(left, right)]
        for chain in chains:
            for test in chain:
                if test in search.given:
                    return search.rewrite(left, right, test, TRUE, search.given[test])
        for chain in chains:
            if chain[-1].name == "Wasm_3a_descend__as":
                return self.returned(search, left, right, chain)
            if chain[-1].name == self.model:
                args = self.plan.arguments(chain[-1].args)
                return search.rewrite(left, right, chain[-1], self.reply(self.plan.exact, args),
                                      self.fact(search, "by_model", args))
            for tree in chain:
                if tree.name == "Goose_3a_execute" and tree.args[0] == chain[-1] == var("query") and (found := self.entered(tree.args[1])):
                    args, env = found
                    exact = tree.args[2] == self.plan.exact
                    name, policy = ("by_tree", ()) if exact else ("by_residue", tree.args[2].args)
                    fact = call(f"{search.text.local}{name}_{HERE}", *map(search.text.show, (*policy, *args, env)), "query", "whole")
                    return search.rewrite(left, right, tree, self.reply(tree.args[2], args), fact)
        ends = [chain[-1] for chain in chains]
        if ends[0].name == ANSWER != ends[1].name:
            # The source first repeats the tests that led to the call.
            for test in chains[1]:
                if test in search.seen:
                    name, case, _ = search.seen[test]
                    return search.rewrite(left, right, test, Term("." + case), name)
        for reply in ends:
            if reply.name == ANSWER:
                return self.answered(search, left, right, reply) if search.kind == "Bool" else search.answer(left, right, reply)
        return None

    def reply(self, policy, args):
        return Term("Recursion_3a_of", (Term("Recursion_3a_bit", (Term(ANSWER, (policy, *args)),)),))

    def fact(self, search, name, args):
        return call(f"{search.text.local}{name}_{HERE}", *map(search.text.show, args))

    def entered(self, env):
        """The arguments of a call and the scope around it, if this scope is the callee's."""
        values = []
        for slot in reversed(self.plan.slots):
            if env.name != ".Goose_3a_Bind" or env.args[0] != slot:
                return None
            values.append(env.args[1])
            env = env.args[2]
        return self.plan.arguments(values[::-1]), env

    def answered(self, search, left, right, reply):
        """Below its condition, the query has an answer."""
        args = dict(zip(self.plan.names, reply.args[1:]))
        condition = search.simplify(Term("Marks_3a_granted", (proof_recursion.substitute(self.condition, args),)))
        granted = search.prove(condition, TRUE)
        for side in (left, right):
            search.text.count(side)
        answer = f"a{search.fresh}"
        search.fresh += 1
        search.params[answer] = "Bool"
        goal = lambda value: search.goal(*(replace(side, reply, value) for side in (left, right)))
        proof = search.prove(*(search.simplify(replace(side, reply, Term(".Some", (var(answer),)))) for side in (left, right)))
        body = (f"  match test:\n    case Some{{+{answer}}}: {proof}\n"
                f"    case None{{}}: Empty.absurd({goal(Term('.None'))},Rec.never(sure))\n")
        values, facts = search.scope((left, right), body)
        whole = goal(var("test"))
        name = search.helper([*search.binders(values, facts), "+test: Maybe<&2,Bool>", "sure: Rec.Yes(present(test))"], whole, body)
        sure = call(f"{search.text.local}sure_{HERE}", *map(search.text.show, reply.args[1:]), granted)
        return call(name, *values, *(n for n, _ in facts), search.text.show(reply), sure)

    def returned(self, search, left, right, chain):
        """Continue the emitted code with the reply of the query."""
        observe, *blocks, resume, run, _ = chain
        if observe != left or observe.name != "Wasm_3a_observe" or resume.name != "Wasm_3a_resume" or not run.name.startswith(RUN):
            raise Unsupported(f"a call of a recursive query below {observe.name} and {resume.name}")
        show = search.text.show
        locals_ = resume.args[1]
        args = self.plan.machine_arguments(run)
        reply = self.reply(self.plan.modulo, args).args[0]
        flow = Term("Recursion_3a_back", (reply, locals_))
        for block in reversed(blocks):
            at = next(i for i, x in enumerate(block.args) if self.plan.is_flow(x))
            flow = Term(block.name, (*block.args[:at], flow, *block.args[at + 1:]))
        for side in (left, right):
            search.text.count(side)
        goal = search.goal(left, right)
        rest = search.prove(search.simplify(Term(observe.name, (flow,))), right)
        fact = call(f"ran_{HERE}", *map(show, args), *self.plan.pointers, "m")
        body = (f"  Nested.passes(True{{}},[{','.join(rests(blocks, show))}],{show(run)},{show(locals_)},{show(reply)},m,"
                f"{self.plan.limit},{show(right)},{fact},{rest})\n")
        values, facts = search.scope((left, right), body)
        name = search.helper(search.binders(values, facts), goal, body)
        return call(name, *values, *(n for n, _ in facts))
