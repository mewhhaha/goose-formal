"""Generate structural inductions matching the two distance readers.

The checked result relates the actual M.run from the extractor to G.eval on
the actual Capture.tree. This code only proposes a proof. In particular,
BendTT checks every local, counter, recursion depth and helper call against
both independently generated terms.
"""
from dataclasses import dataclass
import json
import os
import re
import subprocess

import diagnostic_sweep
from trusted import bend, kernel, reference


@dataclass(frozen=True)
class Term:
    name: str
    args: tuple = ()
    opener: str = ""

    def __str__(self):
        if self.opener == "=":
            return f"+{self.name} => {self.args[0]}"
        if not self.opener:
            return self.name
        return self.name + self.opener + joined(self.args) + {"(": ")", "{": "}"}[self.opener]

    def walk(self):
        yield self
        for arg in self.args:
            yield from arg.walk()

    def replace(self, visit):
        altered = visit(self)
        if altered is not None:
            return altered
        return Term(self.name, tuple(arg.replace(visit) for arg in self.args), self.opener)


def parse(text):
    """Only applications, constructors, names, nats and duplicable lambdas."""
    text = re.sub(r"\s", "", text)
    symbol = re.compile(r"[~\w.]+")

    def read(i):
        if text[i] == "+":
            j = text.index("=>", i)
            arg, end = read(j + 2)
            return Term(text[i + 1:j], (arg,), "="), end
        match = symbol.match(text, i)
        assert match, text[i:i + 80]
        i = match.end()
        if i == len(text) or text[i] not in "({":
            return Term(match[0]), i
        op = text[i]
        i += 1
        args = []
        while text[i] not in ")}":
            arg, i = read(i)
            args.append(arg)
            if text[i] == ",":
                i += 1
        assert (op, text[i]) in [("(", ")"), ("{", "}")]
        return Term(match[0], tuple(args), op), i + 1

    term, end = read(0)
    assert end == len(text), text[end:end + 50]
    return term


def joined(values):
    return ",".join(map(str, values))


def formal(values, ty):
    return joined(f"+{v}: {ty}" for v in values)


def good(atom):
    return "S.Good{" + atom + "}"


def call(name, *args):
    return name + "(" + joined(args) + ")"


def execute(expr, env):
    return call("G.execute", expr, env, "S.Exact{}")


def bind(slot, value, tail):
    return "G.Bind{" + str(slot) + "n," + value + "," + tail + "}"


def environment(slots, values, tail):
    for slot, value in zip(slots, values, strict=True):
        if slot is not None:
            tail = bind(slot, value, tail)
    return tail


def model_term(term, values):
    def go(t, names):
        if t.opener == "=":
            slot = int(t.name[1:])
            args = {**names, slot: t.name}
            return "+" + t.name + " => " + go(t.args[0], args)
        if re.fullmatch(r"v\d+", t.name):
            return names[int(t.name[1:])]
        name = "M." + t.name if t.name.startswith(("loop", "fn")) else t.name
        if not t.opener:
            return name
        return name + t.opener + joined(go(a, names) for a in t.args) + {"(": ")", "{": "}"}[t.opener]

    return go(term, dict(enumerate(values)))


# Physical slots in Capture.bend, in order of parameters in Model.bend.
# The hidden pair of the inner-loop result in the copy loop has no name
# on the source side. The two projections are already in locals 8 and 13.
SLOTS = {
    "Cell": [*range(9), 11, 12, 13, 15, 16, 17, 18],
    "Copy": [*range(9), 11, 12, 13, 15, 16, None, 23, 24],
    "Row": [*range(9), 11, 12],
    "Seed": list(range(11)),
    "Query": [0, 1, 2],
}
LABEL = {"1": "Cell", "2": "Copy", "0": "Row", "3": "Seed"}
CHILDREN = {"Cell": (), "Copy": (), "Row": ("Cell", "Copy"), "Seed": ("Row",), "Query": ("Seed",)}
# Loop bounds that depend on the *original* inputs. Keep these atoms
# unchanged when passing through a nested G.Expanded.
USES = {"Cell": (), "Copy": (), "Row": (1, 2), "Seed": (0, 1, 2), "Query": (0, 1, 2)}
FIRST = {"Cell": 1, "Copy": 0, "Row": 1, "Seed": 0}
HEADER = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./DistanceReaders.bend as K
"""


def expression(term, child, values, loops):
    def go(t):
        if t.name == "body1":
            return Term("C.body1()")
        if t.name == "G.Recur":
            return Term(child)
        if t.name in {"G.Across", "G.Limited"}:
            [name] = [name for name, body in loops.items() if body == t.args[-1]]
            if t.name == "G.Across":
                fuel = call("S.visits", values[int(str(t.args[0])[:-1])])
            else:
                fuel = call("S.allowed", "64n", values[2])
            rounds = call(name + ".rounds", fuel, *(values[p] for p in USES[name]))
            return Term("G.Expanded{" + rounds + "}")

    return str(term.replace(go))


def contains_loop(term):
    return any(t.name in {"G.Across", "G.Limited"} for t in term.walk())


def preparation(name, loops, expr):
    """Expand one lexical body at a time, independently of its enclosing scope."""
    root = name == "Query"
    values = ["left", "right", "limit"]

    def loop(t):
        [label] = [child for child, body in loops.items() if body == t.args[-1]]
        return label

    def raw(t):
        def replace(s):
            if s.name == "body1":
                return Term("C.body1()")
            if s.name in {"G.Across", "G.Limited"}:
                return Term(s.name, s.args[:-1] + (Term(loop(s) + ".source()"),), s.opener)
        return str(t.replace(replace))

    def cooked(t):
        return expression(t, "G.Recur{}", values, loops)

    # Every active binder must preserve the three input lookups, both
    # when Goose keeps it for sizing and when it retains the old scope.
    # This includes the self-bindings in the argument list of a loop.
    def visit(t, depth=0):
        more = "  " * (depth + 2)
        args = t.args
        if not contains_loop(t):
            return "{==}"
        env = f"env{depth}"
        saved = [f"h{p}x{depth}" for p in range(3)]
        if t.name in {"G.Across", "G.Limited"}:
            child = loop(t)
            raw_slot = int(str(args[0])[:-1]) if t.name == "G.Across" else int(str(args[1])[:-1]) - 1
            f = "K.sized" if t.name == "G.Across" else "K.counted"
            return call(f, *args[:-1], child + ".source()", env,
                        call(child + ".body", *(values[p] for p in USES[child]), "G.Recur{}"),
                        values[raw_slot], saved[raw_slot], call(child + ".prepared", env, *values, *saved))
        if t.name == "G.Block":
            (x,) = args
            return call("K.wrapped", raw(x), env, cooked(x), "\n" + more + visit(x, depth))
        if t.name == "G.If":
            return call("K.either", *map(raw, args), env, *map(cooked, args),
                        *("\n" + more + visit(x, depth) for x in args))
        assert t.name == "G.Let", t.name
        slot, initial, rest = args
        key = int(str(slot)[:-1])
        assert key >= 3 or str(initial) == "G.Name{" + str(slot) + "}"
        d = depth + 1
        binder = f"+env{d} => +h0x{d} => +h1x{d} => +h2x{d} => "
        return call("K.scoped", slot, raw(initial), raw(rest), env,
                    cooked(initial), cooked(rest), *values, *saved, *saved,
                    "\n" + more + visit(initial, depth), "\n" + more + binder + visit(rest, d))

    goal = call("program", *values) if root else call("body", *(values[p] for p in USES[name]), "G.Recur{}")
    return f"""
def source() -> G.Expr:
  {raw(expr)}

def prepared(+env0:G.Env,+left:S.Value,+right:S.Value,+limit:S.Value,
             +h0x0:{{G.lookup(env0,0n) == left : S.Value}},
             +h1x0:{{G.lookup(env0,1n) == right : S.Value}},
             +h2x0:{{G.lookup(env0,2n) == limit : S.Value}}) ->
  {{K.prepare(source(),env0) == {goal} : G.Expr}}:
  K.seal(source(),{goal},{raw(expr)},{cooked(expr)},env0,{{==}},{{==}},
    {visit(expr)})
"""


def induction(name, loops, tree, model, number):
    """Match one model call to its syntax under an arbitrary tail environment.

    Start with good loop locals. An assignment can fail, so bind its
    continuation only after naming the successful atom. At a back edge
    the updated counter can also fail. Only the successful case applies
    the induction hypothesis with one fewer round.
    """
    root = name == "Query"
    expr = tree if root else loops[name]
    function = "fn89472" if root else "loop0_" + number
    raw = model.split("def " + function + "(")[1].split("\ndef ")[0]
    term = parse(raw.split(" -> S.Value:" if root else "case 1n++n:")[-1])
    target = "M." + function
    slots = SLOTS[name]
    atoms = [f"a{k}" for k in range(len(slots))]
    vs = list(map(good, atoms))
    vals = [f"v{k}" for k in range(len(slots))]
    uses = USES[name]
    arguments = formal([vals[p] for p in uses], "S.Value")
    out = [HEADER] + [f"import ./Source{j}.bend as {j}" for j in CHILDREN[name]]

    def scope(values):
        return call("scope", *values, "tail")

    def rounds(n, values=vs):
        return call("rounds", n, *(values[p] for p in uses))

    def body(child, values=vs):
        return call("body", *(values[p] for p in uses), child)

    if root:
        out.append(f"""
def program({formal(vals, 'S.Value')}) -> G.Expr:
  {expression(expr, 'G.Abort{}', vals, loops)}

def scope({formal(vals, 'S.Value')},tail:G.Env) -> G.Env:
  {environment(slots, vals, 'tail')}

{preparation(name, loops, expr)}
def materialized(+x:S.Value,+y:S.Value,+z:S.Value,+env:G.Env,
                 a:{{G.lookup(env,0n) == x : S.Value}},b:{{G.lookup(env,1n) == y : S.Value}},
                 c:{{G.lookup(env,2n) == z : S.Value}}) ->
  {{G.prepare(C.tree(),env) == program(x,y,z) : G.Expr}}:
  K.program(source(),C.tree(),env,env,program(x,y,z),{{==}},{{==}},{{==}},prepared(env,x,y,z,a,b,c))

def expanded(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat) ->
  {{G.prepare(C.tree(),C.inputs(xs,ys,limit)) == program(S.view(xs),S.view(ys),S.word64(limit)) : G.Expr}}:
  materialized(S.view(xs),S.view(ys),S.word64(limit),C.inputs(xs,ys,limit),{{==}},{{==}},{{==}})
""")
        assert expr.name == "G.Block"
        expr, = expr.args
        for j in range(3):
            assert term.name == "S.seq" and str(term.args[0]) == f"v{j}"
            term = term.args[1]
    else:
        prefix = arguments + "," if arguments else ""
        out.append(f"""
def body({prefix}+child: G.Expr) -> G.Expr:
  {expression(expr, 'child', vals, loops)}

{preparation(name, loops, expr)}
def rounds(n: Nat{',' + arguments if arguments else ''}) -> G.Expr:
  G.descend(n,0n,{body('G.Recur{}', vals)})

def turn({prefix}+n: Nat) -> {{{rounds('1n+n', vals)} == G.Block{{{body(rounds('n', vals), vals)}}} : G.Expr}}:
  {{==}}

def scope({formal(vals, 'S.Value')},tail:G.Env) -> G.Env:
  {environment(slots, vals, 'tail')}

def invalid(n: Nat,{formal(atoms[:-2] + atoms[-1:], 'S.Atom')}) ->
  {{{call(target, 'n', *vs[:-2], 'S.Fault{}', vs[-1])} == S.Fault{{}} : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+_: {{==}}
""")

    def prove(g, m, current, env, depth=0):
        values = list(map(good, current))
        space = "\n" + " " * (6 + depth * 2)

        def source(node):
            return expression(node, rounds("n"), values, loops)

        def model_value(node):
            return model_term(node, values)

        if m.name == "S.choose" and g.name == "G.If":
            test, yes, no = m.args
            guard, left, right = g.args
            return call("K.branch", env, source(guard), source(left), source(right),
                        model_value(test), model_value(yes), model_value(no), "{==}",
                        space + prove(left, yes, current, env, depth + 1),
                        space + prove(right, no, current, env, depth + 1))
        if m.name == "S.bind" and g.name == "G.Let":
            slot, initial, tail = g.args
            value, rest = m.args
            j = int(rest.name[1:])
            k = int(slot.name[:-1])
            atom = f"b{depth}"
            new = current[:]
            assert j <= len(new)
            new[j:j + 1] = [atom]
            inside = prove(tail, rest.args[0], new, bind(k, good(atom), env), depth + 1)
            ok = prove(initial, value, current, env, depth + 1) if value.name.startswith("loop0_") else "{==}"
            return call("K.assign", env, slot, source(initial), source(tail), space + model_value(rest),
                        space + model_value(value), "{==}", space + ok, space + "+" + atom + " => " + inside)
        if m.name.startswith("loop0_") and g.name == "G.Let":
            bound = []
            aliases = []
            while g.name == "G.Let":
                key, expr, g = g.args
                aliases.append((key, expr, g))
                bound.append(int(key.name[:-1]))
            nested = LABEL[m.name[-1]]
            assert bound == [slot for slot in SLOTS[nested] if slot is not None]
            args = m.args[1:]
            old = [current[int(t.name[1:])] for t in args[:-2]]
            # Keep each environment lookup in a separate premise, so
            # comparing the quoted execution against an abstract body
            # never needs to reduce the entire stack of rebindings.
            bindings = []
            local = env
            visible = [a for k, a in zip(SLOTS[nested], old) if k is not None]
            for (key, expr, tail), value in zip(aliases[:-2], visible, strict=True):
                assert str(expr) == f"G.Name{{{key}}}", (expr, key)
                bindings.append(f"K.alias({key},{local},{source(tail)},{value},{model_value(m)},{{==}},")
                local = bind(int(key.name[:-1]), good(value), local)
            (key, expr, _), (limit, last, _) = aliases[-2:]
            if nested != name:
                assert g.name in {"G.Across", "G.Limited"}
                assert str(expr) == f"G.Integer{{{FIRST[nested]}n}}"
                assert str(args[-2]) == f"S.word({FIRST[nested]}n)"
                start = call(nested + ".start", model_value(m.args[0]), *old, model_value(args[-1]), env)
                actual = source(g)
                assert actual.startswith("G.Expanded{")
                jump = call("K.nested", local, key, limit, expr.args[0], last, actual[len("G.Expanded{"):-1],
                            model_value(args[-1]), model_value(m), "{==}", "{==}", space + start)
            else:
                assert g.name == "G.Recur" and str(last) == f"G.Name{{{limit}}}"
                end = current[int(args[-1].name[1:])]
                lhs = call(target, "n", *map(good, old), "v", good(end))
                jump = call("K.tick", local, key, limit, expr, rounds('n'), "(+v => " + lhs + ")",
                            space + model_value(args[-2]), end, "{==}", "{==}", "+a => {==}",
                            space + call("invalid", "n", *old, end),
                            space + "+next => " + call("agree", "n", *old, "next", end, env))
            return space.join(bindings + [jump]) + ')' * len(bindings)
        assert m.name in {"S.calculate", "S.apply"}, (m.name, g.name)
        return "{==}"

    proof = prove(expr, term, atoms, scope(vs))
    if root:
        out.append(f"""def result({formal(atoms, 'S.Atom')},+tail:G.Env) ->
  {{{call(target, *vs)} == {execute(call('program', *vs), scope(vs))} : S.Value}}:
  {proof}

def translation(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat) ->
  {{M.run(xs,ys,limit) == G.eval(C.tree(),C.inputs(xs,ys,limit),S.Exact{{}}) : S.Value}}:
  +a = S.view(xs)
  +b = S.view(ys)
  +c = S.word64(limit)
  +x : S.Atom = S.View{{0n,S.count(xs),xs}}
  +y : S.Atom = S.View{{0n,S.count(ys),ys}}
  +z : S.Atom = S.Word{{S.bits64(limit)}}
  +u : S.Value = S.Good{{x}}
  +v : S.Value = S.Good{{y}}
  +w : S.Value = S.Good{{z}}
  K.conclude(M.run(xs,ys,limit),M.fn89472(u,v,w),C.tree(),C.inputs(xs,ys,limit),
             program(a,b,c),program(u,v,w),scope(u,v,w,G.EmptyEnv{{}}),
             {{==}},expanded(xs,ys,limit),{{==}},{{==}},result(x,y,z,G.EmptyEnv{{}}))
""")
    else:
        first = f"S.word({FIRST[name]}n)"
        turn = call("turn", *(vs[p] for p in uses), "n")
        out.append(f"""def agree(fuel: Nat,{formal(atoms, 'S.Atom')},+tail:G.Env) ->
  {{{call(target, 'fuel', *vs)} == {execute(rounds('fuel'), scope(vs))} : S.Value}}:
  match fuel:
    case 0n: {{==}}
    case 1n++n:
      %Equal.sym(G.Expr,{rounds('1n+n')},G.Block{{{body(rounds('n'))}}},{turn}) :
        {{{call(target, '1n+n', *vs)} == {execute('_', scope(vs))} : S.Value}}
      {proof}

def stopped(n: Nat,{formal(atoms[:-2], 'S.Atom')}) ->
  {{{call(target, 'n', *vs[:-2], first, 'S.Fault{}')} == S.Fault{{}} : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+_: {{==}}

def start(+n: Nat,{formal(atoms[:-2], 'S.Atom')},end:S.Value,+tail:G.Env) ->
  {{{call(target, 'n', *vs[:-2], first, 'end')} ==
   S.bind(end,+v => {execute(rounds('n'), scope([*vs[:-2], first, 'v']))}) : S.Value}}:
  match end:
    case S.Fault{{}}: {call('stopped', 'n', *atoms[:-2])}
    case S.Good{{e}}: {call('agree', 'n', *atoms[:-2], 'S.Word{' + str(FIRST[name]) + 'n}', 'e', 'tail')}
""")
    return "\n".join(out) + "\n"


def generate(work):
    raw = (work / "Capture.bend").read_text()
    model = (work / "Model.bend").read_text()
    tree = parse(raw.split("def tree() -> G.Expr:")[1].split("def inputs(")[0])
    bodies = (t.args[-1] for t in tree.walk() if t.name in {"G.Across", "G.Limited"})
    loops = dict(zip(("Seed", "Row", "Cell", "Copy"), bodies, strict=True))
    for number, name in [*LABEL.items(), (None, "Query")]:
        (work / f"Source{name}.bend").write_text(induction(name, loops, tree, model, number))


def check_mutations(work, book):
    target = "SourceCopy_3a_agree"
    diagnostic_sweep.reject(work / "Column.bendtt", target,
                            *diagnostic_sweep.variants(book, target, "Model_3a_loop0__2"))

    # Both slices are well typed. Size the outer loop from the second
    # one while retaining the derivation that uses the first one.
    target = "materialized"
    tree = "Capture_3a_tree"
    terms = diagnostic_sweep.closure(book, target)
    before, after = (f"(.Goose_3a_Across, ({kernel.contract_nat(i)}, (" for i in [0, 1])
    assert terms[tree].count(after) == 1
    diagnostic_sweep.reject(work / "Extent.bendtt", target,
                            *diagnostic_sweep.substitute(terms, tree, before, after))
    print("BendTT rejected a rotation reading prev twice and an outer loop sized from the second slice")


def audit(work, book, cap):
    modules = cap.modules()
    functions = json.loads(modules["capture.json"])
    signature = {name: getattr(cap, name)
                 for name in ("parameters", "results", "memory", "reference", "globals", "writer")}
    kernel.audit_tree(book, modules["Capture.bend"], functions["functions"])
    kernel.audit_inputs(book, signature, functions, "diag_edit_distance", None)
    terms = reference.declarations(book)
    for name in ("Cell", "Copy", "Row", "Seed"):
        for goal in ("agree", "start", "turn", "prepared"):
            assert f"Source{name}_3a_{goal}" in terms, (name, goal)
    assert {"expanded", "prepared", "materialized", "result"} <= terms.keys()
    statement = ("translation : ∀+x0 : (List -.Q2 -Nat) -> ∀+x1 : (List -.Q2 -Nat) -> ∀+x2 : Nat -> "
                 "{(Model_3a_run +x0 +x1 +x2) == (Goose_3a_eval Capture_3a_tree +(Capture_3a_inputs x0 x1 x2) "
                 "+(.Semantics_3a_Exact, ())) : Semantics_3a_Value} =")
    assert terms["translation"].splitlines()[0] == statement
    print("Source reference audit", reference.audit(work, book, target=False, contracts=False))


def prove(work, cap):
    folder = work / "Translation"
    folder.mkdir()
    generate(work)
    env = dict(os.environ)
    command = bend.command("bend", work, env)
    subprocess.run([*command, "SourceQuery.bend", "-o", "Translation/Proof.bendtt"], cwd=work, env=env, check=True)
    kernel.kernel_check(folder)
    book = (folder / "Proof.bendtt").read_text()
    audit(work, book, cap)
    print("Checked the complete distance source translation for arbitrary inputs")
    check_mutations(folder, book)
