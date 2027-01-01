"""Propose concrete inputs for operation builders with known node helpers.

An empty answer map cannot witness the successive table reads in the
precondition. Thread intermediate tables through the answers, then prove
that the original entry accepts them. Each local has a separate equality
so checking the last store need not replay the full history of the table.
"""

from functools import reduce

from proof_callees import subterms
from proof_terms import Term, Unsupported, substitute


CONJUNCTION = """def builder_and(+x: G.Expr, +y: G.Expr, +env: G.Env, +policy: S.Policy,
  +a: S.Value, +b: S.Value,
  first: {G.execute(x,env,policy) == a : S.Value},
  second: {G.execute(y,env,policy) == b : S.Value}) ->
  {G.execute(G.Binary{S.And{},x,y},env,policy) == S.binary(S.And{},policy,a,b) : S.Value}:
  %Equal.sym(S.Value,G.execute(x,env,policy),a,first) :
    {S.binary(S.And{},policy,_,G.execute(y,env,policy)) == S.binary(S.And{},policy,a,b) : S.Value}
  %Equal.sym(S.Value,G.execute(y,env,policy),b,second) :
    {S.binary(S.And{},policy,a,_) == S.binary(S.And{},policy,a,b) : S.Value}
  {==}"""


def guarded_builder(book, params, reduced, shared):
    """Connect the reduced entry used by both proofs to the contract's original G.eval.

    A single conversion replays every earlier table update at each use of a
    later row. Give each binding its own proof, including those inside the
    right side of a short-circuit test. The next step only needs its value.
    """
    # The unfolding libraries use proof_paths, which imports this module.
    import proof_recursion
    import proof_unfolding

    class BuilderRun(proof_unfolding.Running):
        def written(self, tree, env, seen=None):
            text, proof = super().written(tree, env, seen)
            if len(text) > 400:
                text = self.define("held", f"S.Value:\n  {text}")
            return text, proof

        def parts(self, tree, env):
            if tree.name == ".Goose_3a_Binary" and tree.args[0].name == ".Semantics_3a_And":
                a, b = tree.args[1:]
                left, right = self.show(a), self.show(b)
                here, policy = self.show(env), self.show(self.policy)
                x, first = self.written(a, env, (left, here))
                y, second = self.written(b, env, (right, here))
                return (f"S.binary(S.And{{}},{policy},{x},{y})",
                        f"builder_and({left},{right},{here},{policy},{x},{y},{first},{second})", True)
            return super().parts(tree, env)

    def normal(term):
        return book.quote(book.unquote(term))

    policy = Term(".Semantics_3a_Exact")
    inputs = Term("Capture_3a_inputs", tuple(proof_recursion.var(p) for p in params))
    env = normal(inputs)
    tree = normal(Term("Requires_3a_entry"))
    shown = proof_recursion.Text(params, "entry")
    shown.heavy = {**shown.heavy, ".Goose_3a_Binary": "G.Expr", ".Goose_3a_Update": "G.Expr"}
    shown.LONG = 185
    shown.lighten()
    shown.names.update({term: label.pretty() for term, label in shared.items()})
    show = shown.show
    run = BuilderRun("expanded", params, policy, normal, show)
    shown.params = run.types
    end, proof = run.written(tree, env, (show(tree), show(env)))
    proof = run.law("entered", (tree, inputs, env, policy), end, "{==}", proof)
    args = ", ".join(params)
    start = f"G.execute({show(tree)},C.inputs({args}),S.Exact{{}})"
    prepared = f"G.eval(Requires.entry(),C.inputs({args}),S.Exact{{}})"
    return [CONJUNCTION, *shown.definitions, *run.definitions,
            f"def checked_entry({run.formal()}) ->\n  {{{start} == {end} : S.Value}}:\n  {proof}",
            f"def entered_builder({run.formal()}) ->\n  {{{prepared} == {reduced} : S.Value}}:\n"
            f"  Equal.trans(S.Value,{prepared},{start},{reduced},\n"
            f"    Unfold.evaluated(Requires.entry(),C.inputs({args}),S.Exact{{}},{show(tree)},{{==}}),\n"
            f"    Equal.trans(S.Value,{start},{end},{reduced},checked_entry({args}),{{==}}))"]


def number(n):
    return Term("#", (n,))


def atom(name, *args):
    return Term(".Semantics_3a_" + name, args)


def pair(x, y):
    return atom("Pair", x, y)


def cells(items):
    return reduce(lambda tail, x: Term(".Con", (x, tail)), reversed(items), Term(".Nil"))


# Leave -1 symbolic. Expanding its 32-bit representation in unary would
# turn even the first comparison between two identical rows into a large proof.
ABSENT = Term("$absent")
EMPTY = atom("EmptyRecord")


def node(kind, **fields):
    # The guard only reads the prefix through nodes.right.
    row = [number(0), number(0), number(kind), number(0), ABSENT, ABSENT, ABSENT, number(0), number(0)]
    for name, value in fields.items():
        row[{"first": 4, "last": 5, "left": 7, "right": 8}[name]] = number(value)
    return cells(row)


def table(rows):
    return atom("Field", number(4), atom("Table", cells(rows)), EMPTY)


def reply(rows, arg, value, result):
    key = pair(table(rows), pair(atom("Word", number(arg)), pair(atom("Word", number(value)), EMPTY)))
    return pair(key, result)


def example(capture):
    name = capture.evidence["function"]
    if name not in ("operation_return", "operation_reject_if", "operation_variant_arm"):
        return None
    names = {f["root"]: f["function"] for f in capture.evidence["functions"]}
    order = [names[root] for root, _, _ in capture.known]
    if sorted(order) != ["append_child", "new_node"]:
        return None

    answers = {key: [] for key in order}
    arm = name == "operation_variant_arm"
    initial = [] if arm else [node(11), node(15)]
    rows = initial.copy()

    def create(kind):
        index = len(rows)
        result = pair(atom("Word", number(index)), table(rows + [node(kind)]))
        answers["new_node"].append(reply(rows, kind, 0, result))
        rows.append(node(kind))
        return index

    def attach(parent, kind, child):
        linked = rows.copy()
        linked[parent] = node(kind, first=child, last=child)
        answers["append_child"].append(reply(rows, parent, child, table(linked)))
        rows[parent] = linked[parent]

    if arm:
        owner = create(32)
        pattern = create(52)
        rows[owner] = node(32, left=pattern)
        attach(pattern, 52, create(17))
        create(48)
    elif name == "operation_return":
        attach(create(33), 33, 1)
    else:
        branch = create(27)
        rows[branch] = node(27, left=1)
        rejected = create(11)
        rows[branch] = node(27, left=1, right=rejected)
        value = create(15)
        result = create(33)
        attach(result, 33, value)
        attach(rejected, 11, result)
    replies = [reduce(lambda rest, x: pair(x, rest), reversed(answers[key]), EMPTY) for key in order]
    if arm:
        return (cells(initial), number(0), number(0), Term(".False"), number(0), *replies)
    return (cells(initial), number(0), number(1), number(0), *replies)


STEPS = """def witness_entry(+env: G.Env, +expr: G.Expr,
                  ready: {G.prepare(Requires.entry(),env) == expr : G.Expr},
                  executes: {G.execute(expr,env,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(Requires.entry(),env,S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(G.Expr,G.prepare(Requires.entry(),env),expr,ready) :
    {G.execute(_,env,S.Exact{}) == S.bit(True{}) : S.Value}
  executes

def witness_stage(refresh: Bool, +slot: Nat, +rest: G.Expr, +env: G.Env, +v: S.Atom,
                  ok: {G.execute(rest,G.Bind{slot,S.Good{v},env},S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {S.stage(refresh,S.Good{v},+arg => G.execute(rest,G.Bind{slot,arg,env},S.Exact{})) == S.bit(True{}) : S.Value}:
  match refresh:
    case True{}: ok
    case False{}: ok

def witness_rest(+slot: Nat, +rest: G.Expr, +env: G.Env, +next: G.Env, +v: S.Atom,
                 save: {G.Bind{slot,S.Good{v},env} == next : G.Env},
                 ok: {G.execute(rest,next,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(rest,G.Bind{slot,S.Good{v},env},S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(G.Env,G.Bind{slot,S.Good{v},env},next,save) : {G.execute(rest,_,S.Exact{}) == S.bit(True{}) : S.Value}
  ok

def witness_let(+expr: G.Expr, +slot: Nat, +rhs: G.Expr, +rest: G.Expr, +env: G.Env, +next: G.Env, +v: S.Atom,
                body: {expr == G.Let{slot,rhs,rest} : G.Expr},
                save: {G.Bind{slot,S.Good{v},env} == next : G.Env},
                fact: {G.execute(rhs,env,S.Exact{}) == S.Good{v} : S.Value},
                ok: {G.execute(rest,next,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(expr,env,S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(G.Expr,expr,G.Let{slot,rhs,rest},body) : {G.execute(_,env,S.Exact{}) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,G.execute(rhs,env,S.Exact{}),S.Good{v},fact) :
    {S.stage(G.replaces(slot,rhs),_,+arg => G.execute(rest,G.Bind{slot,arg,env},S.Exact{})) == S.bit(True{}) : S.Value}
  witness_stage(G.replaces(slot,rhs),slot,rest,env,v,witness_rest(slot,rest,env,next,v,save,ok))

def witness_and(+expr: G.Expr, +x: G.Expr, +y: G.Expr, +env: G.Env,
                both: {expr == G.Binary{S.And{},x,y} : G.Expr},
                first: {G.execute(x,env,S.Exact{}) == S.bit(True{}) : S.Value},
                last: {G.execute(y,env,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(expr,env,S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(G.Expr,expr,G.Binary{S.And{},x,y},both) : {G.execute(_,env,S.Exact{}) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,G.execute(x,env,S.Exact{}),S.bit(True{}),first) :
    {S.binary(S.And{},S.Exact{},_,G.execute(y,env,S.Exact{})) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,G.execute(y,env,S.Exact{}),S.bit(True{}),last) :
    {S.binary(S.And{},S.Exact{},S.bit(True{}),_) == S.bit(True{}) : S.Value}
  {==}"""


def witness(book, inputs, signature, share):
    """Supply each concrete binding to its continuation once."""
    facts = {
        Term("Nat.cmp", (ABSENT, ABSENT)): ("EQ", "same"),
        Term("Signed_3a_compare32", (ABSENT, number(0))): ("LT", "sign"),
    }
    helpers = []
    extra = {}

    def normal(term):
        return book.quote(book.unquote(term))

    def local(expr, env):
        current = Term("Goose_3a_execute", (expr, env, atom("Exact")))
        lines, used = [], {}
        for _ in range(12):
            current = normal(current)
            if current.name == ".Semantics_3a_Good" and all(
                    t.name.startswith(".") or t.name == "#" or t == ABSENT for t in subterms(current)):
                return current, lines, used
            test = next((t for t in subterms(current) if t in facts), None)
            if test is None:
                test = next((t for t in subterms(current) if t.name == "Nat.cmp" and
                             t.args[0] == ABSENT and t.args[1].name == "#" and t.args[1].args[0] < 16), None)
                if test is not None:
                    label = "beyond" + str(test.args[1].args[0])
                    facts[test] = ("GT", label)
                    extra[label] = test.pretty()
            if test is None:
                raise Unsupported(f"could not witness {expr.brief()}: {current.brief(535)}")
            result, lemma = facts[test]
            used[test] = (result, lemma)
            goal = share.render(substitute(current, test, Term("$_")), _="Cmp")
            lines.append(f"  %Equal.sym(Cmp,{test.pretty()},{result}{{}},{lemma}) : "
                         f"{{{goal} == ")
            current = substitute(current, test, Term("." + result))
        raise Unsupported("too many builder comparisons")

    expressions = {}

    def expression(expr):
        if expr in expressions:
            return expressions[expr]
        if expr.name == ".Goose_3a_Let":
            slot, x, y = expr.args
            body = f"G.Let{{{slot.pretty()},{expression(x)},{expression(y)}}}"
        elif expr.name == ".Goose_3a_Binary" and expr.args[0] == atom("And"):
            _, x, y = expr.args
            body = f"G.Binary{{S.And{{}},{expression(x)},{expression(y)}}}"
        else:
            body = expr.pretty()
        i = len(helpers)
        helpers.append(f"def witness_expr{i}() -> G.Expr:\n  {body}")
        expressions[expr] = f"witness_expr{i}()"
        return expressions[expr]

    def part(expr, name, env, environment):
        if expr.name == ".Goose_3a_Binary" and expr.args[0] == atom("And"):
            a, b = expr.args[1:]
            left, right = expression(a), expression(b)
            first = part(a, left, env, environment)
            last = part(b, right, env, environment)
            return f"witness_and({name},{left},{right},{environment},{{==}},{first},{last})"
        step = expr.name == ".Goose_3a_Let"
        if step:
            slot, x, y = expr.args
            right = expression(x)
        else:
            right, x = name, expr
        val, lines, used = local(x, env)
        if not step and val != atom("Good", atom("Bit", Term(".True"))):
            raise Unsupported("the witness guard did not hold")
        i = len(helpers)
        given = "S.bit(True{})"
        if step:
            helpers.append(f"def witness_value{i}(+absent: Nat) -> S.Atom:\n  {val.args[0].pretty()}")
            given = f"S.Good{{witness_value{i}(absent)}}"
        selected = [(t, lemma, result) for t, (result, lemma) in used.items()]
        params = "".join(f", +{lemma}: {{{t.pretty()} == {result}{{}} : Cmp}}" for t, lemma, result in selected)
        args = "".join("," + lemma for _, lemma, _ in selected)
        rewrites = "".join(line + given + " : S.Value}\n" for line in lines)
        helpers.append(f"def witness_ok{i}(+absent: Nat{params}) ->\n"
                       f"  {{G.execute({right},{environment},S.Exact{{}}) == {given} : S.Value}}:\n"
                       f"{rewrites}  {{==}}")
        fact = f"witness_ok{i}(absent{args})"
        if not step:
            return fact
        slotnum = slot.pretty()
        env2 = Term(".Goose_3a_Bind", (slot, val, env))
        helpers.append(f"def witness_env{i}(+absent: Nat) -> G.Env:\n  G.Bind{{{slotnum},{given},{environment}}}")
        rest = expression(y)
        proof = part(y, rest, env2, f"witness_env{i}(absent)")
        return (f"witness_let({name},{slotnum},{right},{rest},{environment},witness_env{i}(absent),"
                f"witness_value{i}(absent),{{==}},{{==}},{fact},{proof})")

    entry = normal(Term("Requires_3a_entry"))
    args = ', '.join(x.pretty() for x in inputs)
    start = normal(Term("Capture_3a_inputs", inputs))
    helpers.append(f"def witness_inputs(+absent: Nat) -> G.Env:\n  C.inputs({args})")
    code = expression(entry)
    proof = part(entry, code, start, "witness_inputs(absent)")
    definitions = "\n\n".join(share.definitions + helpers)
    params = "".join(f", +{k}: {{{t} == GT{{}} : Cmp}}" for k, t in extra.items())
    supplied = ",{==}" * len(extra)
    if len(inputs) != len(signature):
        raise Unsupported("unexpected operation builder signature")
    names = list(signature)
    types = list(signature.values())
    packed = ", ".join(names)
    binders = ", ".join(f"+{p}: {t}" for p, t in zip(names, types))
    sigma = "".join(f"(&{p}:{t} -> " for p, t in zip(names, types))
    end = ")" * len(names)
    goal = sigma + f"{{G.eval(Requires.entry(), C.inputs({packed}), S.Exact{{}}) == S.bit(True{{}}) : S.Value}}" + end
    return f"""{STEPS}

{definitions}

def negative(+absent: Nat, high: {{Z.high(31n,absent) == True{{}} : Bool}}) ->
  {{Z.compare32(absent,0n) == LT{{}} : Cmp}}:
  %Equal.sym(Bool,Z.high(31n,absent),True{{}},high) : {{Z.order(_,Z.high(31n,0n),absent,0n) == LT{{}} : Cmp}}
  {{==}}

def witness_pack({binders},
                 +env: G.Env, inputs: {{C.inputs({packed}) == env : G.Env}},
                 good: {{G.eval(Requires.entry(),env,S.Exact{{}}) == S.bit(True{{}}) : S.Value}}) ->
  {goal}:
  {"".join(f"({p}," for p in names)}
  %Equal.sym(G.Env,C.inputs({packed}),env,inputs) : {{G.eval(Requires.entry(),_,S.Exact{{}}) == S.bit(True{{}}) : S.Value}}
  good{end}

def witness_prepared(+absent: Nat) ->
  {{G.prepare(Requires.entry(),witness_inputs(absent)) == {code} : G.Expr}}:
  {{==}}

def witness_piece(+absent: Nat, +same: {{Nat.cmp(absent,absent) == EQ{{}} : Cmp}}, +sign: {{Z.compare32(absent,0n) == LT{{}} : Cmp}}{params}) ->
  {{G.execute({code},witness_inputs(absent),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}:
  {proof}

def offered(+absent: Nat, +same: {{Nat.cmp(absent,absent) == EQ{{}} : Cmp}}, +sign: {{Z.compare32(absent,0n) == LT{{}} : Cmp}}{params}) ->
  {goal}:
  witness_pack({args},witness_inputs(absent),{{==}},
    witness_entry(witness_inputs(absent),{code},witness_prepared(absent),witness_piece(absent,same,sign{"".join("," + k for k in extra)})))

def Safety.satisfiable():
  offered(Z.mask(32n),Edge.same(Z.mask(32n)),negative(Z.mask(32n),Sign.highest(31n)){supplied})"""
