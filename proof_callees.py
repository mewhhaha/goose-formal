"""Propose a proof of a procedure whose callees are given by their results.

A caller is easy to run. Its callees are not: they contain loops over the
digits of a number. So both runs of the caller, the captured body and the
compiled code, see a variable in place of a callee. They then stop at the
call, and an equation from the callee's own proof supplies the result. Both
runs get the same term for it, so they agree at the end.

Nothing here is trusted. A wrong result only makes a lemma fail.
"""

import re
from itertools import product

from proof_stages import RUN, Stages
from proof_terms import FUNCTION, Term, Unsupported, binders, variables, wrap

EXECUTE = "Goose_3a_execute"
LENDS = {".Wasm_3a_" + x for x in ("LendEvents", "LendSaved", "LendBytes", "LendConstant", "LendChoice")}
LOGGED, UNSIGNED = "N.logged", "Parts.unsigned"
# The byte in front of the operand of a recorded access.
ACCESSES = {"cg_get": 32, "cg_set": 33}


IMPORTS = """import ./Emission.bend as N
import ./Parts.bend as Parts
"""
MACHINES = """import ./EmissionMachine.bend as HM
import ./EventMachine.bend as EM
import ./FieldCalls.bend as F
import ./Fields.bend as FM
import ./LebCall.bend as Call
import ./LebMachine.bend as LM
"""


def good(value):
    return Term(".Semantics_3a_Good", (value,))


def number(n):
    return Term("#", (n,))


def listed(items, end=Term(".Nil")):
    for x in reversed(items):
        end = Term(".Con", (x, end))
    return end


def replaced(term, before, after):
    if term == before:
        return after
    if term.name == "#" or not term.args:
        return term
    return Term(term.name, tuple(replaced(x, before, after) for x in term.args))


def subterms(term, seen=None):
    """Every distinct subterm, the outer ones first."""
    seen = set() if seen is None else seen
    if term in seen:
        return
    seen.add(term)
    yield term
    if term.name != "#":
        for x in term.args:
            yield from subterms(x, seen)


def bound(environment, slot):
    """The value of a name in a captured environment."""
    while environment.name == ".Goose_3a_Bind":
        key, value, environment = environment.args
        if key == number(slot):
            return value.args[0] if value.name == ".Semantics_3a_Good" else None
    return None


def member(record, ordinal):
    while record is not None and record.name == ".Semantics_3a_Field":
        key, value, record = record.args
        if key == number(ordinal):
            return value
    return None


def local(locals_, slot):
    while locals_.name == ".Wasm_3a_SetAt":
        key, value, locals_ = locals_.args
        if key == number(slot):
            return value
    return None


def cell(fields, offset):
    while fields.name == ".Wasm_3a_Cell":
        key, value, fields = fields.args
        if key == number(offset):
            return value
    return None


def access(events, enabled, code, params, tag, slot):
    """The result of an access to a local: a row unless it is a parameter, and two groups of bytes."""
    rows = Term(LOGGED, (events, enabled, params, code, number(tag), slot))
    return good(Term(".Semantics_3a_Pair", (
        Term(".Semantics_3a_Table", (rows,)),
        Term(".Semantics_3a_Buffer", (code, listed([number(tag)], Term(UNSIGNED, (slot,))))))))


def elements(term):
    out = []
    while term.name == ".Con":
        out.append(term.args[0])
        term = term.args[1]
    return out if term.name == ".Nil" else None


def appended(value):
    """The buffer and the bytes that a call added to it."""
    if value.name != ".Semantics_3a_Good" or value.args[0].name != ".Semantics_3a_Buffer":
        return None
    xs, ys = value.args[0].args
    return None if elements(ys) is None else (xs, elements(ys))


def chosen(flag, yes, no):
    """One result for both values of a flag, with the choice inside the bytes."""
    if yes == no:
        return yes
    (xs, a), (zs, b) = appended(yes) or (None, None), appended(no) or (None, None)
    if xs is None or xs != zs:
        return None

    def pick(kind, x, y):
        return x if x == y else Term("Bool.pick", (kind, flag, x, y))

    nats = Term("$List<&2,Nat>")
    if len(a) == len(b):
        ys = listed([pick(Term("Nat"), x, y) for x, y in zip(a, b)])
    else:
        ys = pick(nats, listed(a), listed(b))
    return good(Term(".Semantics_3a_Buffer", (xs, ys)))


def applies(capture, wasm):
    """Whether a procedure is a run of direct calls that write its record."""
    emission = capture.emission or {}
    return bool(emission.get("procedure") and emission.get("calls") and "code" in emission and not wasm["procedure"]["depth"])


class Callees:
    """The results of a caller's direct callees, on both sides."""

    def __init__(self, book, capture, wasm, target):
        self.book, self.capture = book, capture
        book.opaque.update((LOGGED, UNSIGNED))
        self.names = {c["function_index"]: c["name"] for c in wasm["callees"]}
        # The caller's code keeps the names of its callees, apart from the runtime's.
        self.codes = {i: book.quote(book.invoke(f"Target_3a_callee{i}", ())) for i, n in self.names.items()}
        self.spelled = {self.codes[i]: Term(f"Target.callee{i}") for i, n in self.names.items() if not n.startswith("$")}
        self.indices = {name: i for i in self.names if (name := self.spelled.get(self.codes[i]))}
        book.opaque.update(name.name for name in self.indices)
        self.helpers, self.count = [], 0
        self.writer = re.search(r"^def (writer\d+)\(", target, re.M)
        self.recorded = False

    def flags(self, term):
        """The open flags that a callee reads itself."""
        names = [f"p{len(self.capture.parameters) - len(self.capture.globals) + i}" for i in range(len(self.capture.globals))]
        return [n for n in names if "$" + n in variables(term)]

    def direct(self, call):
        """The result of a call that runs through for every value of the flags."""
        flags = self.flags(call)

        def value(left, term):
            if left:
                name = Term("$" + left[0])
                yes, no = (value(left[1:], replaced(term, name, Term(x))) for x in (".True", ".False"))
                return yes and no and chosen(name, yes, no)
            result = self.book.quote(self.book.unquote(term))
            return result if appended(result) else None

        return value(flags, call), flags

    def lemma(self, types, statement, flags, proof="{==}"):
        name = f"fact{self.count}"
        self.count += 1
        binds = ", ".join(f"+{n}: {t}" for n, t in types.items())
        if flags:
            cases = "\n".join(f"    case {' '.join(x + '{}' for x in case)}: {proof}" for case in product(("True", "False"), repeat=len(flags)))
            proof = f"match {' '.join(flags)}:\n{cases}"
        self.helpers.append(f"def {name}({binds}) ->\n  {statement}:\n  {proof}")
        return f"{name}({', '.join(types)})"

    def machine(self, body, call, whole, types):
        """The result of a compiled call, and a proof of it. The call has a variable for its code."""
        index = self.indices.get(body)
        if index is None:
            return None
        name, hole = self.names[index], Term("$callee")
        if name in ACCESSES:
            state = next((x for x in call.args if x.name == ".Wasm_3a_SetAt"), None)
            slot, record = local(state, 1), local(state, 0)
            pointer, _, fields = record.args
            (header0, rows), (header2, packed) = cell(fields, 0).args, cell(fields, 5).args
            data0, _, _, events = rows.args
            data2, _, code = packed.args
            enabled, params = cell(fields, 4).args[0], cell(fields, 115).args[0]
            tag, slot = ACCESSES[name], slot.args[0]
            result = access(events, enabled, code, params, tag, slot)
            self.accesses(index, tag)
            # The lemma, the call and its result are spelled alike. The kernel
            # then compares them without a look at the callee.
            given = (events, enabled, code, params, slot, pointer, data0, header0, data2, header2, Term("$m"))
            lent = Term("HM.fields", (Term("HM.row"), events, code, enabled, params, data0, header0, data2, header2))
            locals_ = whole.args[1]
            whole = replaced(whole, locals_, replaced(locals_, fields, lent))
            told = Term("N.accessed", (events, enabled, params, code, number(tag), slot))
            return result, told, whole, Term(f"access{index}", given).pretty()
        else:
            result, flags = self.direct(replaced(call, hole, self.codes[index]))
            proof = "{==}"
            if result is None:
                return None
        here = replaced(whole, hole, body)
        return result, result, whole, self.lemma(types, f"{{{here.pretty()} ==\n   {result.pretty()} : S.Value}}", flags, proof)

    def accesses(self, index, tag):
        """The compiled access is proved once. Its operand goes through the general writer of numbers."""
        name, code = f"access{index}", f"Target.callee{index}()"
        if any(h.startswith(f"def {name}_in(") for h in self.helpers):
            return
        if not self.writer:
            raise Unsupported("an access needs the writer of its operand")
        self.recorded = True
        state = ("+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, "
                 "+d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat")
        given, inner = "events,on,code,params,slot,r,d,h,b,k,m", f"events,on,code,params,slot,{tag}n"
        fields = "W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,HM.fields(HM.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}}"
        writer = f"FM.Procedure{{Call.code(),9n+{name}_more(),W.BaseLocals{{}}}}"
        source, after = f"EM.source({inner})", f"N.accessed(events,on,params,code,{tag}n,slot)"
        self.helpers += [
            f"def {name}_more() -> Nat:\n  Nat.sub(LM.allowance({code}),9n)",
            f"""def {name}_in(+fuel: Nat, {state}) ->
  {{W.emit_with({code},{fields},m,11n,fuel) ==
   EM.paths_in({inner},{writer},fuel,k,m) : S.Value}}:
  {{==}}""",
            f"""def {name}({state}) ->
  {{W.emit({code},{fields},m,11n) == {after} : S.Value}}:
  HM.linked({code},{fields},m,EM.paths_in({inner},{writer},10n,k,m),
    {source},{after},{name}_in(10n,{given}),
    HM.finished_with({writer},{tag}n,events,on,code,params,slot,k,m,F.all_at({name}_more(),W.BaseLocals{{}},EM.fields({tag}n,slot),k,m)),
    N.registered({inner}))"""]


class Lending(Stages):
    """The turns of a compiled run, with a callee's result in place of its run."""

    def __init__(self, book, types, callees):
        super().__init__(book, types)
        self.callees = callees

    def shorten(self, code):
        """The code with a name for the body of each callee."""
        if code in self.callees.spelled:
            return self.callees.spelled[code]
        if code.name == "#" or not code.args:
            return code
        return Term(code.name, tuple(map(self.shorten, code.args)))

    def result(self, walk, frame):
        """The value after a call, and the parts of the lemma for that turn."""
        state, code, plan, rest = walk.args
        if state.name != ".Wasm_3a_Resting" or plan.name not in LENDS or code.name != ".Wasm_3a_Call":
            return None
        index, arity, body, tail = code.args
        hole, after = Term("$callee"), Term("$c0")
        kept = {tail: after} if tail.args else {}
        for piece in self.pieces(Term(walk.name, (state, tail, plan, rest))):
            kept.setdefault(piece, Term(f"$c{len(kept)}"))
        routes = self.routes(rest, lambda c: kept.get(c, c))
        opened = Term(walk.name, (state, Term(code.name, (index, arity, hole, kept.get(tail, tail))), plan, routes))
        value = self.turn(opened, frame)
        if value.name != RUN or value.args[2].name != "Bool.pick":
            return None
        _, fits, then, other = value.args[2].args
        landing = then.args[0].args[0]
        call = landing.args[0]
        if hole not in subterms(call) or hole in subterms(replaced(then, call, Term("$_"))):
            return None
        whole = self.folded(plan, call)
        found = self.callees.machine(body, call, whole, self.types)
        if found is None:
            return None
        result, told, whole, fact = found
        end = self.book.quote(self.book.unquote(replaced(value, value.args[2], replaced(then, call, result))))
        return opened, value, fits, then, other, call, told, fact, end, kept, body, whole

    def folded(self, plan, call):
        """The call of a callee's runner as the interpreter spells it, before any of its steps."""
        locals_ = next(x for x in call.args if x.name in (".Wasm_3a_SetAt", ".Wasm_3a_FlagAt", ".Wasm_3a_BaseLocals"))
        head, room = {"LendEvents": ("emit", (plan.args[1],)), "LendSaved": ("emit", (plan.args[1],)), "LendBytes": ("run", ()),
                      "LendConstant": ("signed__const", ()), "LendChoice": ("field__const", ())}[plan.name[9:]]
        whole = Term("Wasm_3a_" + head, (Term("$callee"), locals_, Term("$m"), *room))
        if self.book.quote(self.book.invoke(whole.name, tuple(map(self.book.unquote, whole.args)))) != call:
            raise Unsupported("a call is not spelled by its runner")
        return whole

    def prove(self, fuel, walk, frame):
        lent = self.result(walk, frame)
        if lent is None:
            return super().prove(fuel, walk, frame)
        opened, value, fits, then, other, call, result, fact, end, kept, body, whole = lent
        at, self.count = self.count, self.count + 1
        real = {name: code for code, name in kept.items()}
        after = end.args[2]
        for name, code in real.items():
            after = replaced(after, name, code)
        proof, answer = self.prove(fuel - 1, after, frame)
        hole, one = Term("$callee"), Term(".Succ", (Term("$fuel"),))
        code = opened.args[1]
        closed = Term(opened.name, (opened.args[0], Term("$whole"), *opened.args[2:]))
        names = [hole, *real]
        binds = "".join(f", +{n.name[1:]}: W.Code" for n in names)
        start = self.run(one, closed, frame).pretty()

        def turned(walk):
            parts = (*value.args[:2], walk, *value.args[3:])
            return f"{{{Term(RUN, parts).pretty()} ==\n   {end.pretty()} : S.Value}}"

        picked = Term("Bool.pick", (value.args[2].args[0], Term("$_"), then, other))
        self.helpers.append(
            f"def turn{at}({self.binders}{binds}, +whole: W.Code, +fuel: Nat, same: {{{code.pretty()} == whole : W.Code}},\n"
            f"    fits: {{True{{}} == {fits.pretty()} : Bool}}, ran: {{{result.pretty()} == {whole.pretty()} : S.Value}}) ->\n"
            f"  {{{start} ==\n   {end.pretty()} : S.Value}}:\n"
            f"  %same : {{{self.run(one, Term(closed.name, (closed.args[0], Term('$_'), *closed.args[2:])), frame).pretty()} ==\n"
            f"   {end.pretty()} : S.Value}}\n"
            f"  %fits : {turned(picked)}\n"
            f"  %ran : {turned(replaced(then, call, Term('$_')))}\n  {{==}}")
        spelled = body
        self.helpers.append(f"def fits{at}() -> {{True{{}} == {replaced(fits, hole, spelled).pretty()} : Bool}}:\n  {{==}}")
        exposed = Term(code.name, (*code.args[:2], spelled, self.named(real.get(code.args[3], code.args[3]))))
        opening = self.unfolding(walk.args[1], exposed) if self.named(walk.args[1]) else None
        left = Term("#", (fuel - 1,))
        here = self.run(Term(".Succ", (left,)), self.spell(walk), frame)
        middle = self.run(left, self.spell(after), frame)
        given = [*self.types, spelled.pretty(), *(self.named(c).pretty() for c in real.values()),
                 self.named(walk.args[1]).pretty(), left.pretty()]
        called = replaced(whole, hole, spelled)
        step = (f"turn{at}({', '.join(given)}, {opening}(), fits{at}(),\n"
                f"      Equal.sym(S.Value,{called.pretty()},{result.pretty()},{fact}))")
        self.helpers.append(
            f"def from{at}({self.binders}) ->\n  {{{here.pretty()} ==\n   {answer.pretty()} : S.Value}}:\n"
            f"  Equal.trans(S.Value,{here.pretty()},\n    {middle.pretty()},\n    {answer.pretty()},\n    {step},\n    {proof})")
        return f"from{at}({self.args})", answer


class Body:
    """The captured body of a caller, with a variable for every callee that has a known result."""

    def __init__(self, book, callees, names):
        self.book, self.callees = book, callees
        evidence = callees.capture.evidence
        words = {t["id"]: t["text"] for t in evidence["tokens"]}
        nodes = {n["id"]: n for n in evidence["nodes"]}
        self.functions = {f["index"]: (words[nodes[f["root"]]["token"]], len(f["params"])) for f in evidence["functions"]}
        self.names = names
        self.bodies = {}

    def shape(self, tree):
        """The tree with the bodies of known callees taken out."""
        if tree.name == "#" or not tree.args:
            return tree
        if tree.name == ".Goose_3a_Call":
            index = tree.args[0].args[0]
            if index and self.functions[index][0] in set(ACCESSES) | self.known:
                return Term(tree.name, (tree.args[0], self.taken(index, tree.args[1], self.functions[index][1])))
        return Term(tree.name, tuple(map(self.shape, tree.args)))

    def taken(self, index, body, count):
        if count:
            if body.name != ".Goose_3a_Let":
                raise Unsupported("expected the arguments of a call")
            slot, value, rest = body.args
            return Term(body.name, (slot, self.shape(value), self.taken(index, rest, count - 1)))
        self.bodies[index] = body
        return Term(f"$b{index}")

    def prepared(self, tree, environment):
        """The captured tree after its loops are unrolled, and the same for each callee."""
        self.known = set(self.callees.names.values())
        shape = self.shape(tree)
        self.real = {}
        for index, body in list(self.bodies.items()):
            ready = self.book.quote(self.book.invoke("Goose_3a_prepare", (self.book.unquote(body), environment)))
            name = Term(f"C.body{index}")
            self.real[index] = (name if ready == body else Term("G.expand", (name, Term(".Goose_3a_EmptyEnv"))), ready)
        return shape

    def run(self, shape, environment, policy):
        """The states of the source run in front of each call, and the result."""
        value = self.book.quote(self.book.invoke(EXECUTE, (self.book.unquote(shape), environment, policy)))
        states = []
        while (call := self.waiting(value)) is not None:
            if len(states) > 200:
                raise Unsupported("the source has too many calls")
            result, fact = self.fact(call)
            states.append((value, call, result, fact))
            value = self.book.quote(self.book.unquote(replaced(value, call, result)))
        if any(v.startswith("$b") for v in variables(value)):
            raise Unsupported("a call depends on another call without a known result")
        return states, value

    def waiting(self, value):
        """The next call whose arguments are known."""
        inner = {b for t in subterms(value) if t.name == FUNCTION for b in [t.args[0].name]}
        for t in subterms(value):
            if t.name == EXECUTE and re.fullmatch(r"\$b\d+", t.args[0].name) and not variables(t.args[1]) & inner:
                return t
        return None

    def fact(self, call):
        hole, environment, policy = call.args
        index = int(hole.name[2:])
        name = self.functions[index][0]
        spelled, ready = self.real[index]
        here = replaced(call, hole, spelled)
        if name in ACCESSES:
            slots = self.parameters[index]
            record, slot = bound(environment, slots[0]), bound(environment, slots[1])
            events, enabled, code, params = (member(record, i) for i in (0, 1, 2, 25))
            values = [x.args[0] for x in (events, enabled, code, params, slot)]
            result = access(*values[:4], ACCESSES[name], values[4])
            proof = f"N.registered({','.join(x.pretty() for x in values)},{ACCESSES[name]}n)"
            return result, self.callees.lemma(self.types, f"{{{here.pretty()} ==\n   {result.pretty()} : S.Value}}", [], proof)
        result, flags = self.callees.direct(replaced(call, hole, ready))
        if result is None:
            raise Unsupported(f"no result is known for the call of {name}")
        return result, self.callees.lemma(self.types, f"{{{here.pretty()} ==\n   {result.pretty()} : S.Value}}", flags)

    def lemmas(self, states, value, prefix):
        """The run of the shape with the real callees ends in the given value."""
        types, args = self.types, ", ".join(self.types)
        binds = ", ".join(f"+{n}: {t}" for n, t in types.items())
        holes = {Term(f"$b{i}"): spelled for i, (spelled, _) in self.real.items()}
        bodies = "".join(f", +{h.name[1:]}: G.Expr" for h in holes)
        proof, helpers = "{==}", []
        for n in reversed(range(len(states))):
            state, call, result, fact = states[n]
            after = states[n + 1][0] if n + 1 < len(states) else value
            helpers.append(
                f"def {prefix}{n}({binds}{bodies},\n    ran: {{{result.pretty()} == {call.pretty()} : S.Value}},\n"
                f"    rest: {{{after.pretty()} ==\n     {value.pretty()} : S.Value}}) ->\n"
                f"  {{{state.pretty()} ==\n   {value.pretty()} : S.Value}}:\n"
                f"  %ran : {{{replaced(state, call, Term('$_')).pretty()} ==\n   {value.pretty()} : S.Value}}\n  rest")
            real = call
            for hole, spelled in holes.items():
                real = replaced(real, hole, spelled)
            given = "".join(f", {spelled.pretty()}" for spelled in holes.values())
            proof = (f"{prefix}{n}({args}{given},\n    Equal.sym(S.Value,{real.pretty()},{result.pretty()},{fact}),\n    {proof})")
        return helpers, proof


def parameters(tree, functions, found):
    """The names of each callee's parameters in the captured tree."""
    if tree.name == "#" or not tree.args:
        return found
    if tree.name == ".Goose_3a_Call" and tree.args[0].args[0] not in found:
        index, body, slots = tree.args[0].args[0], tree.args[1], []
        for _ in range(functions[index][1]):
            slots.append(body.args[0].args[0])
            body = body.args[2]
        found[index] = slots
    for x in tree.args:
        parameters(x, functions, found)
    return found


def source(book, callees, names, types, policy):
    """A proof that the captured body has the returned value."""
    environment = book.invoke("Capture_3a_inputs", tuple(Term("$" + n) for n in names))
    tree = book.quote(book.invoke("Capture_3a_tree", ()))
    body = Body(book, callees, names)
    body.types = types
    body.parameters = parameters(tree, body.functions, {})
    shape = body.prepared(tree, environment)
    states, value = body.run(shape, environment, book.unquote(policy))
    helpers, proof = body.lemmas(states, value, "source")
    binds, args = ", ".join(f"+{n}: {t}" for n, t in types.items()), ", ".join(types)
    given = f"C.inputs({', '.join(names)})"
    real = shape
    for index, (spelled, _) in body.real.items():
        real = replaced(real, Term(f"$b{index}"), spelled)
    helpers += [
        f"def prepared(+env: G.Env) ->\n  {{G.prepare(C.tree(),env) == {real.pretty()} : G.Expr}}:\n  {{==}}",
        f"def meaning({binds}) ->\n  {{G.eval(C.tree(),{given},{policy.pretty()}) ==\n   {value.pretty()} : S.Value}}:\n"
        f"  %Equal.sym(G.Expr,G.prepare(C.tree(),{given}),{real.pretty()},prepared({given})) :\n"
        f"    {{G.execute(_,{given},{policy.pretty()}) ==\n     {value.pretty()} : S.Value}}\n  {proof}"]
    return helpers, f"meaning({args})", value
