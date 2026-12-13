"""Generate candidate proofs. Every result must pass the ordinary kernel checks."""


from itertools import product


def laws(safety, capture, contracts, expected):
    # Reuse the exact quantified totality goal, including its precondition.
    goal = safety.split("\nlaw satisfiable:")[0].split("\nlaw calls:")[0]
    goal = goal.replace("law total:", "law defined:")
    if expected is None:
        return goal
    if not contracts:
        goal = "import ./Goose.bend as G\nimport ./Capture.bend as C\n" + goal
    context = goal.split("law defined:\n")[1].split("  (&answer:")[0]
    args = ", ".join(f"p{i}" for i in range(len(capture.parameters)))
    observed = f"G.eval(expected(), C.inputs({args}), S.Exact{{}})"
    if capture.predicate:
        observed = f"S.predicate({observed})"
    result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
    return goal + f"""
def expected() -> G.Expr:
  {expected}

law returns:
{context}  {{Model.run({args}) == {observed} : {result}}}
"""


def literals(expr):
    if type(expr) is int:
        yield expr
    if isinstance(expr, list):
        for arg in expr[1:]:
            yield from literals(arg)


def return_proof(capture, names, expected):
    # Compute small closed branches and leave an open successor tail.
    # Large constants need no enumeration when conversion suffices.
    if capture.parameters in ([6], [5], [9], [4], [7], [8]):
        bound = 1 + max((*literals(expected), *(n["integer"] for n in capture.evidence["nodes"]
                        if n["kind"] == 12 and 0 <= n["integer"] <= 255)), default=-1)
        if bound > 0:
            cases = "".join(f"    case {i}n:\n      {{==}}\n" for i in range(bound))
            return f"  match p0:\n{cases}    case {bound}n+tail:\n      {{==}}"
    flags = [name for name, ty in zip(names, capture.parameters) if ty == 1]
    if 0 < len(flags) <= 6:
        body = "  match " + " ".join(flags) + ":\n"
        return body + "\n".join(f"    case {' '.join(pattern)}:\n      {{==}}"
                                for pattern in product(("True{}", "False{}"), repeat=len(flags)))
    return "  {==}"


def row_search(predicate):
    """Abstract the signed bounds tests and the unsigned access check.

    Application to the concrete inputs must convert to Model.run. A guess
    that conflates two different indices will fail at that last step.
    """
    goal = "H.visit(C.tree(),C.inputs(rows,id),inside,lo,hi)"
    if predicate:
        goal = f"S.predicate({goal})"
        result, ty, answer = "Maybe<&2,Bool>", "Bool", "Some{answer}"
        method, decision = "predicate", "test_with"
    else:
        result, ty, answer = "S.Value", "S.Atom", "S.Good{answer}"
        method, decision = "result", "tree_with"

    cases = []
    orders = ["LT{}", "EQ{}", "GT{}"]
    for inside, lo, hi in product(["True{}", "False{}"], orders, orders):
        args = f"{inside},{lo},{hi}"
        if inside == "False{}" and lo != "LT{}" and hi == "LT{}":
            proof = f"Empty.absurd(Goal({args},rows,id),valid)"
        else:
            proof = f"A.{method}(A.{decision}(C.tree(),C.inputs(rows,id),H.Row{{{args}}}))"
        cases.append(f"    case {inside} {lo} {hi}:\n      {proof}")

    prefix = f"""import ./Signed.bend as Z
import ./Guard.bend as H
import ./Semantics.bend as S

def Goal(inside: Bool, lo: Cmp, hi: Cmp, rows: List<&2,List<&2,Nat>>, id: Nat) -> Type:
  (&answer:{ty} -> {{{goal} == {answer} : {result}}})

def checked(+inside: Bool, +lo: Cmp, +hi: Cmp, +rows: List<&2,List<&2,Nat>>, +id: Nat,
            valid: H.Covered(inside,lo,hi)) -> Goal(inside,lo,hi,rows,id):
  match inside lo hi:
""" + "\n".join(cases) + "\n"
    body = """  +p0 = p0
  +p1 = p1
  +size = S.rows(p0)
  checked(Nat.is_lt(p1,size),Z.compare(p1,0n),Z.compare(p1,size),p0,p1,H.covered(p1,size))"""
    return prefix, body


def script(capture, contracts, expected):
    names = [f"p{i}" for i in range(len(capture.parameters))]
    entry = contracts and contracts.entry
    args = ", ".join(names)
    binders = ", ".join(names + (["allowed"] if entry else []))
    decision, proof = ("test", "predicate") if capture.predicate else ("tree", "result")
    prefix = ""
    body = f"  A.{proof}(A.{decision}(C.tree(),C.inputs({args})))"
    if 0 in capture.tables and capture.parameters[1:] == [5]:
        prefix, body = row_search(capture.predicate)
    text = f"""import Base
import ./Auto.bend as A
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
{prefix}
def L.defined({binders}):
{body}

def Safety.total({binders}):
  L.defined({binders})
"""
    if entry:
        # A concrete inhabitant is required even if the body is total
        # on all inputs. Try empty lists, zero words and false flags.
        witness = "{==}"
        for t in reversed(capture.parameters):
            ty = capture.param_type(t)
            default = "False{}" if ty == "Bool" else "0n" if ty == "Nat" else "Nil{}"
            witness = f"({default}, {witness})"
        text += f"\ndef Safety.satisfiable():\n  {witness}\n"
    if expected is not None:
        text += f"""
def L.returns({binders}):
{return_proof(capture, names, expected)}
"""
    return text


def table_paths(capture, root, direct):
    """Match a candidate branch layout to a single table lookup."""
    setup = """  +size = S.rows(p0)
  +order = Nat.cmp(p1,size)
  +row = S.row_at(p0,p1)
  +checks = T.checks(Target.code())
"""
    local = root.startswith("G.If{G.Binary{S.Or{}") and "G.Let{" in root
    if len(capture.definitions) == 1 and capture.predicate and not local:
        return setup + "  Q.compiled(D.tests(body,env,row),order,checks,S.Modulo{m})"
    setup += """  +negative = Cmp.is_lt(Z.compare(p1,0n))
  +limit = Z.compare(p1,size)
  +past = Cmp.is_ge(limit)
  +inside = Cmp.is_lt(order)
  +p : S.Policy = S.Modulo{m}
"""
    cutoff = False
    if not capture.predicate:
        setup += """  +value = D.column(D.no(body),row)
  +absent = A.atom(G.eval(D.yes(body),env,S.Exact{}))
"""
        missing = "S.Good{absent}"
        found = "Q.load(checks,order,S.word(value))"
        source = "S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.Good{absent},S.within(inside,S.word(value)))"
        proof = "K.lookup_path(negative,past,checks,order,value,absent)"
    elif local:
        setup += """  +rule = D.rule(D.no(body),env,row)
  +value = S.cell(row,0n)
  +absent = G.eval(D.yes(body),env,p)
"""
        missing = "absent"
        found = "Q.load(checks,order,Q.control(K.fill(rule,value),order,0n,Q.Finish{}))"
        source = ("S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),absent,"
                  "K.eval(rule,S.within(inside,S.word(value)),inside,p))")
        proof = "D.local(negative,past,absent,order,checks,value,rule,p,{==})"
    else:
        # A helper reads the first column and returns zero on invalid rows.
        cutoff = root.startswith("G.If{G.Binary{S.SignedLt{}")
        expr = "D.no(body)" if cutoff else "body"
        setup += f"""  +helper = T.helper_checks(Target.code())
  +value = S.cell(row,0n)
  +rule = D.rule({expr},env,row)
"""
        missing = "Q.control(K.fill(rule,0n),order,checks,Q.Finish{})"
        found = "Q.load(helper,order,Q.control(K.fill(rule,value),order,checks,Q.Finish{}))"
        source = "K.eval(rule,K.lookup(negative,past,inside,value),inside,p)"
        proof = "K.compiled(negative,past,helper,order,checks,value,rule,p,{==})"

    actual = f"K.branches(negative,past,{missing},{found})"
    if direct:
        actual = f"S.choose(S.bit(negative),{missing},S.choose(S.bit(Cmp.is_lt(limit)),{found},{missing}))"
        proof = f"D.direct(negative,limit,{missing},\n    {found},\n    {source},\n    {proof})"
    if cutoff:
        setup += "  +test = D.threshold(D.condition(body),env)\n"
        proof = f"D.cutoff(Z.compare(p1,test),{actual},\n    {source},\n    {proof})"
    return setup + "  " + proof


def backend(capture, target=None):
    """Propose a control-flow proof using the captured decision tree."""
    if capture.reference or capture.writer or 12 in capture.parameters or not capture.results:
        return None
    root = capture.definitions[-1].split("G.Block{", 1)[1]
    imports = ""
    if 0 in capture.tables and capture.parameters[1:] == [5]:
        imports = """import ./Signed.bend as Z
import ./Tables.bend as T
import ./TypeQuery.bend as K
import ./Auto.bend as A
"""
        # A br_if after two signed less-than tests skips the fallback
        # on the second success. Dynamic tables often use ge_s and eqz.
        branch = "W.LtS64{},W.Step{W.BrIf{"
        direct = target and any("".join(b.code.split()).count(branch) >= 2
                                for b in target.bodies.values())
        proof = table_paths(capture, root, direct)
    elif capture.tables:
        return None
    elif root.startswith("G.If{") and capture.projected:
        proof = "  t = D.tests(D.condition(body),env,Nil{})\n"
        if capture.predicate:
            proof += """  D.paths(t,D.tests(D.yes(body),env,Nil{}),D.tests(D.no(body),env,Nil{}),S.Modulo{m})"""
        else:
            proof += """  +p : S.Policy = S.Modulo{m}
  D.branch(t,G.eval(D.yes(body),env,p),G.eval(D.no(body),env,p),p)"""
    elif capture.predicate and root.startswith("G.Return{G.Not{"):
        proof = "  Q.resumed(D.tests(D.condition(body),env,Nil{}),LT{},0n,Q.Negate{},S.Modulo{m})"
    elif capture.predicate and root.startswith(("G.Return{G.Binary{S.Or{}", "G.Return{G.Binary{S.And{}")):
        proof = "  Q.compiled(D.tests(body,env,Nil{}),LT{},0n,S.Modulo{m})"
    else:
        return None
    names = [f"p{i}" for i in range(len(capture.parameters))]
    args = ", ".join(names)
    binders = ", ".join(names + capture.record_pointers + capture.table_pointers + ["m"])
    repeated = "  +p0 = p0\n  +p1 = p1\n" if capture.tables else ""
    return f"""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Query.bend as Q
import ./PathSearch.bend as D
import ./Target.bend as Target
{imports}
def Target.execution({binders}):
{repeated}  +body = D.unwrap(C.tree())
  +env = C.inputs({args})
{proof}
"""
