"""Use a recursive query as one step in the proof of a caller with loops.

The query keeps the proofs of proof_recursion.py: a call faults or has an
answer, which is the same in the source tree, in the model and in the emitted
code. Here they are written for the record and the tables of the caller. The
search for the caller's proof then only sees the reply of each call.
"""

import re

import proof_recursion
from proof_paths import replace, terms
from proof_recursion import REPLY, RUN, Text, call, rests, same, var
from proof_terms import Term, Unsupported
from trusted.contracts import render

HERE = "called"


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
        self.book = proof_recursion.inspect(bend, run, source_folder, parts, True)
        self.plan = proof_recursion.Plan(self.book, self.view, f"deep{self.index}", 48)
        self.plan.marks = True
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
        if not compiled:
            return source, None
        text = proof_recursion.execution(plan)
        text = re.sub(rf"\bUser\.({'|'.join(sorted(names))})(?=\()", rf"User.\1_{HERE}", text)
        names = set(re.findall(r"^def (\w+)", text, re.M))
        text = re.sub(rf"(?<![\w.+])({'|'.join(sorted(names))})(?=\()", rf"\1_{HERE}", text)
        return source, text.replace("T.code()", f"T.callee{self.view.root}()").replace("T.recursion()", f"T.target{self.view.root}()")
