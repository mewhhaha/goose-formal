"""Prove that a caller with loops meets the conditions of the functions it calls.

The checked program is the source program with `choose(P, call, Fault{})` in
place of each call, for the condition P of the called function. Two proofs
give the equality of both programs. In the first one the loops run in step
with those of the caller's own condition: it shows a value that only asks the
conditions, in the order of the evaluation. In the second one no loop runs:
if that value is there, then the conditions hold and the programs agree.
"""

import proof_unfolding
from proof_paths import replace, row_edit, terms
from proof_recursion import Search, call, unbound, var
from proof_terms import Term, Unsupported, rebuilt

FAULT, TRUE = Term(".Semantics_3a_Fault"), Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (Term(".True"),)),))
DECIDE = "decide"
# The constructors of an atom with the types of their arguments.
ATOMS = {"Bit": ["Bool"], "Word": ["Nat"], "Limit": ["Bool", "Nat"], "Power": ["Nat"], "Flags": ["List<&2,Bool>"],
         "Int": ["Nat", "Nat"], "Float": ["Nat", "Nat"], "View": ["Nat", "Nat", "List<&2,Nat>"], "Pair": ["S.Atom", "S.Atom"],
         "Buffer": ["List<&2,Nat>", "List<&2,Nat>"], "Table": ["List<&2,List<&2,Nat>>"], "Row": ["List<&2,Nat>"],
         "PendingRow": ["List<&2,S.Cell>"], "EmptyRecord": [], "Field": ["Nat", "S.Atom", "S.Atom"]}

DEFINITIONS = """
def reached(v: S.Value) -> Bool:
  match v:
    case S.Good{_}: True{}
    case S.Fault{}: False{}

def decide(b: Bool, x: S.Value, y: S.Value) -> S.Value:
  match b:
    case True{}: x
    case False{}: y
"""

LEMMAS = DEFINITIONS + """
def decided(+b: Bool, +x: S.Value, +y: S.Value, on: Rec.Yes(b), same: {decide(b,x,y) == y : S.Value}) -> {x == y : S.Value}:
  match b:
    case True{}: same
    case False{}: Empty.absurd({x == y : S.Value},Rec.never(on))

def asked(+b: Bool, +e: Bool, on: Rec.Yes(e), ok: Rec.Yes(Rec.unless(b,Bool.not(e)))) -> Rec.Yes(b):
  match b e:
    case True{} _: {==}
    case False{} True{}: Empty.absurd(Rec.Yes(False{}),Rec.never(ok))
    case False{} False{}: Empty.absurd(Rec.Yes(False{}),Rec.never(on))
"""


SCANS = """
def decided_after(+b: Bool,+test: S.Value,+yes: S.Value,+x: S.Value,+y: S.Value,
                  tail: {x == decide(b,y,x) : S.Value}) ->
  {S.choose(test,yes,x) == decide(b,S.choose(test,yes,y),S.choose(test,yes,x)) : S.Value}:
  match b:
    case True{}:
      %tail : {S.choose(test,yes,x) == S.choose(test,yes,_) : S.Value}
      {==}
    case False{}: {==}

# The checked program, its entry walk and the original program take a
# round together. Reduce each before comparing their answers.
def decided_sides(+a: S.Value, +b: S.Value, +c: S.Value, +x: S.Value, +y: S.Value, +z: S.Value,
                  plain: {a == x : S.Value}, entry: {b == y : S.Value}, checked: {c == z : S.Value},
                  rest: {x == decide(flag(y),z,x) : S.Value}) ->
  {a == decide(flag(b),c,a) : S.Value}:
  %Equal.sym(S.Value,a,x,plain) : {_ == decide(flag(b),c,_) : S.Value}
  %Equal.sym(S.Value,b,y,entry) : {x == decide(flag(_),c,x) : S.Value}
  %Equal.sym(S.Value,c,z,checked) : {x == decide(flag(y),_,x) : S.Value}
  rest
"""


# A caller and the function it calls may rely on the same scan. Each
# obligation starts with the original fuel, even when both scans run.
NESTED = """
def asks_both(+guard: S.Value, +next: S.Value, +off: Bool,
              first: {Rec.unless(reached(S.choose(guard,S.bit(True{}),S.Fault{})),off) == True{} : Bool},
              second: {Rec.unless(reached(next),off) == True{} : Bool}) ->
  {Rec.unless(reached(S.choose(guard,next,S.Fault{})),off) == True{} : Bool}:
  match guard:
    case S.Good{S.Bit{True{}}}: second
    case S.Good{S.Bit{False{}}}: first
    case S.Fault{}: first
""" + "".join(f"    case S.Good{{S.{key}{{{','.join('_' for _ in types)}}}}}: first\n"
              for key, types in ATOMS.items() if key != "Bit")


def nested(search, guarded, off):
    """Prove the outer condition and the remaining conditions under the same entry guard."""
    query, answer, fault = guarded.args
    first = Term(guarded.name, (query, TRUE, fault))

    def accepted(term):
        goal = Term("Recursion_3a_unless", (Term("reached", (term,)), off))
        return search.prove(search.simplify(goal), Term(".True"))

    proof, rest = accepted(first), accepted(answer)
    show = search.text.show
    return call("asks_both", show(query), show(answer), show(off), proof, rest)


def is_guard(term):
    return term.name == "Semantics_3a_choose" and term.args[2] == FAULT


def asks_condition(expression):
    """Does the entry ask for a composite condition as a Boolean?"""
    if not isinstance(expression, list):
        return False
    if (expression[:1] == ["if"] and len(expression) == 4 and expression[3] is False
            and isinstance(expression[1], list) and len(expression[1]) == 4 and expression[1][0] == "if"
            and expression[1][2] is True):
        return True
    return any(map(asks_condition, expression[1:]))


def shared_condition(search, left, right):
    """Decide a whole call condition at once instead of branching over all its reads."""
    if not search.around:
        return None
    if right.name == DECIDE and right.args[2] == left:
        entry, checked, _ = right.args
    elif left.name == "Recursion_3a_unless":
        # For totality, advance the entry walk as far as the call check.
        entry, checked = left.args[1], None
    else:
        return None
    off = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (Term(".False"),)),))
    for use in (terms(entry) if checked else search.chain(entry)):
        if use.name != "Semantics_3a_choose" or use.args[2] != off:
            continue
        test = use.args[0]
        if test.name != use.name or test.args[1] != TRUE or not unbound(test) <= search.params.keys():
            continue
        if checked and not any(is_guard(t) and t.args[0] == test for t in terms(checked)):
            continue
        # A non-Boolean and a fault both make a choice fault. Use the
        # same proof for these cases only when no other use remains.
        if any(t.name != use.name or t.args[0] != test or test in t.args[1:]
               for goal in (left, right) for t in terms(goal) if test in t.args):
            continue

        def sides(value):
            return (replace(goal, test, value) for goal in (left, right))

        search.text.count(left)
        search.text.count(right)
        goal = search.goal(*sides(var("test")), test="S.Value")
        yes = search.decided_case(*sides(TRUE))
        no = search.decided_case(*sides(off))
        fail = search.decided_case(*sides(FAULT))
        body = ("  match test:\n"
                f"    case S.Good{{S.Bit{{True{{}}}}}}: {yes}\n"
                f"    case S.Good{{S.Bit{{False{{}}}}}}: {no}\n"
                f"    case S.Fault{{}}: {fail}\n")
        for key, types in ATOMS.items():
            if key != "Bit":
                body += f"    case S.Good{{S.{key}{{{','.join('_' for _ in types)}}}}}: {fail}\n"
        values, facts = search.scope((left, right), body)
        name = search.helper([*search.binders(values, facts), "+test: S.Value"], goal, body)
        return call(name, *values, *(n for n, _ in facts), search.text.show(test))
    return None


def guarded(term):
    """Whether a condition is asked in a term, also in what a value is bound to."""
    return any(is_guard(t) or t.name == "function" and guarded(t.args[1]) for t in terms(term))


def questions(checked):
    """A value that is there only if every condition holds, asked in the order of the evaluation."""
    if any(t.name == ".Goose_3a_Abort" for t in terms(checked)):
        raise Unsupported("a call with a condition inside a loop needs a manual proof")
    known = {}
    repeated = set()

    def plain(term):
        """The term without the conditions that were asked before."""
        if term in known:
            return known[term]
        if term.name == "#" or not term.args:
            return term
        return Term(term.name, tuple(map(plain, term.args)))

    def ask(term):
        term = plain(term)
        if not guarded(term):
            return None
        if is_guard(term):
            condition, value, _ = term.args
            after = ask(value) or TRUE
            # A second evaluation of this call takes the same branches,
            # including any conditional calls inside its result.
            known[term] = (rebuilt(value, lambda t: t.args[1] if is_guard(t) else t)
                           if term in repeated else plain(value))
            return Term(term.name, (condition, after, FAULT))
        if term.name == "Semantics_3a_choose":
            test, yes, no = term.args
            if test.name == "Semantics_3a_binary__with" and test.args[0].name == ".Semantics_3a_And":
                # If the positive arm repeats a call in the conjunction,
                # ask about it once, after reaching its operand.
                calls = {t for t in terms(test) if is_guard(t)}
                if calls and (again := calls.intersection(terms(yes))):
                    repeated.update(again)
                    _, _, a, b = test.args
                    return ask(Term(term.name, (a, Term(term.name, (b, yes, no)), no)))
            first = ask(term.args[0])
            before = dict(known)
            arms = []
            for arm in term.args[1:]:
                known.clear()
                known.update(before)
                arms.append(ask(arm) or TRUE)
            known.clear()
            known.update(before)
            rest = Term(term.name, (plain(term.args[0]), *arms))
            return Term("Semantics_3a_seq", (first, rest)) if first and arms != [TRUE, TRUE] else first or rest
        if term.name == "Semantics_3a_chain" and guarded(term.args[1]):
            first = ask(term.args[0])
            before = dict(known)
            name, body = term.args[1].args
            rest = Term(term.name, (plain(term.args[0]), Term("function", (name, ask(body)))))
            known.clear()
            known.update(before)
            return Term("Semantics_3a_seq", (first, rest)) if first else rest
        found = None
        for i, part in enumerate(term.args):
            more = ask(part)
            if term.name == "Semantics_3a_seq" and i == 1 and not found:
                # What comes later can depend on the first value.
                return more and Term(term.name, (plain(term.args[0]), more))
            if more:
                found = Term("Semantics_3a_seq", (found, more)) if found else more
        return found

    return ask(checked) or TRUE


def walk_fields(tree):
    """The record and cursor of a walk, plus its body without their slot numbers."""
    fuel, cursor, *body = tree.args
    records = {t.args[0] for t in terms(tree) if t.name in (".Goose_3a_Member", ".Goose_3a_Chain")}
    reads = {t.args[0] for t in terms(tree) if t.name == ".Goose_3a_Name"}
    if (fuel != var("n") or len(records) != 1 or cursor in records or reads != {cursor}
            or cursor.name != "#" or any(r.name != "#" for r in records)):
        return None
    record, = records

    def shape(term):
        if not term.args or term.name == "#":
            return term
        if term.name in (".Goose_3a_Member", ".Goose_3a_Chain", ".Goose_3a_Name"):
            return term.name, tuple(map(shape, term.args[1:]))
        return term.name, tuple(map(shape, term.args))

    return record.pretty(), cursor.pretty(), tuple(map(shape, body))


def walk_lemmas(a, b, x, y, show):
    """Prove agreement of two walks that differ in their local slot numbers."""
    ra, ia, _ = x
    rb, ib, _ = y
    test, stop, found, advance, finish = map(show, a.args[2:])
    return f"""def tag_runA(+n: Nat, env: G.Env) -> S.Value:
  G.execute({show(a)},env,S.Exact{{}})

def tag_runB(+n: Nat, env: G.Env) -> S.Value:
  G.execute({show(b)},env,S.Exact{{}})

def tag_context(p: S.Value, id: S.Value) -> G.Env:
  G.Bind{{{ia},id,G.Bind{{{ra},p,G.EmptyEnv{{}}}}}}

def tag_advance(p: S.Value, id: S.Value) -> S.Value:
  G.execute({advance},tag_context(p,id),S.Exact{{}})

def tag_body(+p: S.Value, +id: S.Value, next: S.Value) -> S.Value:
  +e = tag_context(p,id)
  +s : S.Policy = S.Exact{{}}
  S.choose(G.execute({test},e,s),S.choose(G.execute({stop},e,s),
    G.execute({found},e,s),S.seq(tag_advance(p,id),next)),G.execute({finish},e,s))

def tag_equal_step(+a: S.Value,+i: S.Value,+b: S.Value,+j: S.Value,
                   owners: {{a == b : S.Value}}, ids: {{i == j : S.Value}}) ->
  {{tag_advance(a,i) == tag_advance(b,j) : S.Value}}:
  %Equal.sym(S.Value,a,b,owners) : {{tag_advance(_,i) == tag_advance(b,j) : S.Value}}
  %Equal.sym(S.Value,i,j,ids) : {{tag_advance(b,_) == tag_advance(b,j) : S.Value}}
  {{==}}

def tag_equal(n: Nat, +a: G.Env, +b: G.Env,
              +owners: {{G.lookup(a,{ra}) == G.lookup(b,{rb}) : S.Value}},
              +ids: {{G.lookup(a,{ia}) == G.lookup(b,{ib}) : S.Value}}) ->
  {{tag_runA(n,a) == tag_runB(n,b) : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+ +k:
      +p = G.lookup(a,{ra})
      +q = G.lookup(b,{rb})
      +i = G.lookup(a,{ia})
      +j = G.lookup(b,{ib})
      +x : G.Env = G.Bind{{{ia},tag_advance(p,i),a}}
      +y : G.Env = G.Bind{{{ib},tag_advance(q,j),b}}
      +rhs = tag_runB(k,y)
      same = tag_equal(k,x,y,owners,tag_equal_step(p,i,q,j,owners,ids))
      %Equal.sym(S.Value,tag_runA(k,x),rhs,same) : {{tag_body(p,i,_) == tag_body(q,j,rhs) : S.Value}}
      %Equal.sym(S.Value,p,q,owners) : {{tag_body(_,i,rhs) == tag_body(q,j,rhs) : S.Value}}
      %Equal.sym(S.Value,i,j,ids) : {{tag_body(q,_,rhs) == tag_body(q,j,rhs) : S.Value}}
      {{==}}

"""


def shared_walk(lemma, show):
    """Align the same table walk in two different environments.

    A caller can bind more locals than its callee. The induction only
    needs agreement at the record and cursor. Each step reads them through
    the real environment and shadows just the cursor. The kernel checks
    both complete walk bodies against a single step on those two values.
    """
    goal, result = lemma.sides
    if goal.name != "Recursion_3a_unless" or result != Term(".True") or lemma.open or lemma.outer:
        return None
    head, tail = goal.args
    if head.name != "reached" or tail.name != "Bool.not" or tail.args[0].name != "flag":
        return None
    guarded = head.args[0]
    if not is_guard(guarded) or guarded.args[1] != TRUE:
        return None
    left, right = guarded.args[0], tail.args[0].args[0]
    if any(t.name != "Goose_3a_execute" or t.args[0].name != "Goose_3a_walk"
           or t.args[2] != Term(".Semantics_3a_Exact") for t in (left, right)):
        return None
    (a, ea, _), (b, eb, _) = left.args, right.args
    x, y = walk_fields(a), walk_fields(b)
    if not x or not y or x[2] != y[2]:
        return None
    formals = ", ".join(f"+{p}: {t}" for p, t in lemma.params.items())
    others = "\n".join(f"    case S.Good{{S.{key}{{{','.join('_' for _ in types)}}}}}: {{==}}"
                       for key, types in ATOMS.items() if key != "Bit")
    text = walk_lemmas(a, b, x, y, show) + f"""def tag_allow(+v: S.Value) ->
  {{Rec.unless(reached(S.choose(v,S.bit(True{{}}),S.Fault{{}})),Bool.not(flag(v))) == True{{}} : Bool}}:
  match v:
    case S.Good{{S.Bit{{True{{}}}}}}: {{==}}
    case S.Good{{S.Bit{{False{{}}}}}}: {{==}}
    case S.Fault{{}}: {{==}}
{others}

def {lemma.name}(+n: Nat, {formals}) -> {lemma.name}_goal(n, {', '.join(lemma.params)}):
  +a : G.Env = {show(ea)}
  +b : G.Env = {show(eb)}
  +lhs = tag_runA(n,a)
  +rhs = tag_runB(n,b)
  %Equal.sym(S.Value,lhs,rhs,tag_equal(n,a,b,{{==}},{{==}})) :
    {{Rec.unless(reached(S.choose(_,S.bit(True{{}}),S.Fault{{}})),Bool.not(flag(rhs))) == True{{}} : Bool}}
  tag_allow(rhs)"""
    return text.replace("tag_", lemma.name + "_")


def initial_walk(plan, params, total, show, induct):
    """Discharge an outer walk before opening the checks that come after it.

    A call can update the record needed to size another walk. Its entry
    is therefore evaluated twice, once in exact mode and once while
    preparing the bound. Link both evaluations to the caller's first
    check, then use that check once for the rest of the proof.
    """
    goal = plan.normal(total)
    if goal.name != "Recursion_3a_unless":
        return None
    reached, negative = goal.args
    if reached.name != "reached" or negative.name != "Bool.not" or negative.args[0].name != "flag":
        return None
    first = reached.args[0]
    cond = negative.args[0].args[0]
    false = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (Term(".False"),)),))
    if cond.name != "Semantics_3a_choose" or cond.args[2] != false:
        return None
    outer, remaining, _ = cond.args
    exact = Term(".Semantics_3a_Exact")

    def walk(t):
        return t.name == "Goose_3a_execute" and t.args[0].name == "Goose_3a_walk" and t.args[2] == exact

    def general(w):
        return Term(w.name, (var("n"), *w.args[1:]))

    if not walk(outer):
        return None
    source, eb, _ = outer.args
    n = source.args[0]
    b = general(source)
    y = walk_fields(b)
    if not y:
        return None
    rb, ib, shape = y
    candidates = []
    for t in terms(first):
        if walk(t) and t.args[0].args[0] == n:
            info = walk_fields(general(t.args[0]))
            if info and info[2] == shape:
                candidates.append((t, info))
    if len(candidates) != 1:
        return None
    query, x = candidates[0]
    w, ea, _ = query.args
    a = general(w)
    ra, ia, _ = x
    sized = Term(query.name, (w, ea, Term(".Semantics_3a_Modulo", (Term("#", (0,)),))))
    # The bound can be inside an as yet unapplied continuation.
    sizing = replace(first, sized, var("z"))
    if sizing == first:
        return None

    # A checked increment gives a Boolean about overflow under either
    # policy. Prove this even when the value in the cursor is malformed.
    # The fresh binding names the result in the common step of the walk.
    add = Term(".Goose_3a_Compute", (
        Term(".Semantics_3a_Plus"), Term(".True"), Term(".Goose_3a_Name", (a.args[1],)),
        Term(".Goose_3a_Integer", (Term("#", (1,)),))))
    if add not in terms(a.args[3]):
        return None
    slot = 1 + max(t.args[0].args[0] for t in terms(a)
                   if t.name in (".Goose_3a_Member", ".Goose_3a_Chain", ".Goose_3a_Name"))
    ref = Term(".Goose_3a_Name", (Term("#", (slot,)),))
    branch = show(replace(a.args[3], add, ref))
    test, _, found, _, finish = map(show, a.args[2:])
    formals = ", ".join(f"+{p}: {t}" for p, t in params.items())

    def other(key, types):
        names = ",".join(f"v{i}" for i in range(len(types)))
        value = f"S.Good{{S.{key}{{{names}}}}}"
        return f"    case {value}: tag_off(reached(body({value})))"

    others = "\n".join(other(key, types) for key, types in ATOMS.items() if key != "Bit")
    f = replace(sizing, query, var("s"))
    head = replace(replace(reached, query, TRUE), sized, TRUE)
    rest = Term(goal.name, (head, replace(negative, cond, remaining)))
    inner = induct(plan, "asks_inner", params, rest, Term(".True"), "Bool")
    text = walk_lemmas(a, b, x, y, show) + f"""def tag_operands(+item: Maybe<&2,S.Operand>) ->
  {{S.operands(63n,S.Plus{{}},True{{}},S.Modulo{{0n}},item,Some{{1n}}) ==
   S.operands(63n,S.Plus{{}},True{{}},S.Exact{{}},item,Some{{1n}}) : S.Value}}:
  match item:
    case None{{}}: {{==}}
    case Some{{S.Plain{{_}}}}: {{==}}
    case Some{{S.Edge{{_,_}}}}: {{==}}

def tag_checked(+i: S.Value, policy: S.Policy) -> S.Value:
  S.calculate_at(63n,S.Plus{{}},True{{}},policy,i,S.Good{{S.Word{{1n}}}})

def tag_mode(+i: S.Value) ->
  {{tag_checked(i,S.Modulo{{0n}}) == tag_checked(i,S.Exact{{}}) : S.Value}}:
  match i:
    case S.Fault{{}}: {{==}}
    case S.Good{{x}}: tag_operands(S.literal(x))

def tag_safe(+p: S.Value, +id: S.Value, test: S.Value, next: S.Value) -> S.Value:
  +e : G.Env = G.Bind{{{slot}n,test,tag_context(p,id)}}
  +s : S.Policy = S.Exact{{}}
  S.choose(G.execute({test},e,s),S.choose(G.execute({branch},e,s),
    G.execute({found},e,s),S.seq(tag_advance(p,id),next)),G.execute({finish},e,s))

def tag_sizeA(+n: Nat, env: G.Env) -> S.Value:
  G.execute({show(a)},env,S.Modulo{{0n}})

def tag_sized(n: Nat, +a: G.Env, +b: G.Env,
              +owners: {{G.lookup(a,{ra}) == G.lookup(b,{rb}) : S.Value}},
              +ids: {{G.lookup(a,{ia}) == G.lookup(b,{ib}) : S.Value}}) ->
  {{tag_sizeA(n,a) == tag_runB(n,b) : S.Value}}:
  match n:
    case 0n: {{==}}
    case 1n+ +k:
      +p = G.lookup(a,{ra})
      +q = G.lookup(b,{rb})
      +i = G.lookup(a,{ia})
      +j = G.lookup(b,{ib})
      +x : G.Env = G.Bind{{{ia},tag_advance(p,i),a}}
      +y : G.Env = G.Bind{{{ib},tag_advance(q,j),b}}
      +rhs = tag_runB(k,y)
      same = tag_sized(k,x,y,owners,tag_equal_step(p,i,q,j,owners,ids))
      %Equal.sym(S.Value,tag_sizeA(k,x),rhs,same) :
        {{tag_safe(p,i,tag_checked(i,S.Modulo{{0n}}),_) == tag_body(q,j,rhs) : S.Value}}
      %Equal.sym(S.Value,tag_checked(i,S.Modulo{{0n}}),tag_checked(i,S.Exact{{}}),tag_mode(i)) :
        {{tag_safe(p,i,_,rhs) == tag_body(q,j,rhs) : S.Value}}
      %Equal.sym(S.Value,p,q,owners) : {{tag_body(_,i,rhs) == tag_body(q,j,rhs) : S.Value}}
      %Equal.sym(S.Value,i,j,ids) : {{tag_body(q,_,rhs) == tag_body(q,j,rhs) : S.Value}}
      {{==}}

def tag_off(r: Bool) -> {{Rec.unless(r,True{{}}) == True{{}} : Bool}}:
  match r:
    case True{{}}: {{==}}
    case False{{}}: {{==}}

def tag_first(+v: S.Value, +other: S.Value, body: @+t:S.Value -> S.Value,
              ok: {{Rec.unless(reached(body(S.bit(True{{}}))),Bool.not(flag(other))) == True{{}} : Bool}}) ->
  {{Rec.unless(reached(body(v)),Bool.not(flag(S.choose(v,other,S.bit(False{{}}))))) == True{{}} : Bool}}:
  match v:
    case S.Good{{S.Bit{{True{{}}}}}}: ok
    case S.Good{{S.Bit{{False{{}}}}}}: tag_off(reached(body(S.bit(False{{}}))))
    case S.Fault{{}}: tag_off(reached(body(S.Fault{{}})))
{others}

def asks({formals}) ->
  {{{show(goal)} == True{{}} : Bool}}:
  +a : G.Env = {show(ea)}
  +b : G.Env = {show(eb)}
  +k : Nat = {show(n)}
  +rhs = tag_runB(k,b)
  +other = {show(remaining)}
  body : @+s:S.Value -> @+z:S.Value -> S.Value = +s => +z => {show(f)}
  %Equal.sym(S.Value,tag_runA(k,a),rhs,tag_equal(k,a,b,{{==}},{{==}})) :
    {{Rec.unless(reached(body(_,tag_sizeA(k,a))),Bool.not(flag(S.choose(rhs,other,S.bit(False{{}}))))) == True{{}} : Bool}}
  %Equal.sym(S.Value,tag_sizeA(k,a),rhs,tag_sized(k,a,b,{{==}},{{==}})) :
    {{Rec.unless(reached(body(rhs,_)),Bool.not(flag(S.choose(rhs,other,S.bit(False{{}}))))) == True{{}} : Bool}}
  tag_first(rhs,other,+t => body(t,t),asks_inner({', '.join(params)}))"""
    return inner + "\n\n" + text.replace("tag_", "outer_") + "\n"


class Closed(Search):
    """Compare two programs that wait for the same loops, with the result of each loop as a variable."""

    LONGEST = 12_000_000
    TESTS = ("Semantics_3a_acyclic", "Semantics_3a_intervals", "Semantics_3a_ready",
             "Semantics_3a_answer__bit",
             "Semantics_3a_frame__allowed")

    def common_branch(self, left, right):
        """Decide a shared condition once, before expanding the writes in its arms."""
        if left.name != DECIDE or left.args[0].name != "reached":
            return None
        used = set(terms(left.args[1])) | set(terms(right))
        choose = "Semantics_3a_choose"
        for part in self.chain(left.args[0]):
            if part.name != choose:
                continue
            test = part.args[0]
            if test == right or test not in used or test.name.startswith((".", "$")):
                continue
            # Only the test of S.choose can treat a fault and every
            # non-Boolean answer alike. Check all uses in both programs.
            if any(test in t.args and (t.name != choose or test in t.args[1:])
                   for side in (left, right) for t in terms(side)):
                continue
            for side in (left, right):
                self.text.count(side)
            goal = self.goal(*(replace(side, test, var("test")) for side in (left, right)), test="S.Value")
            body = "  match test:\n"
            off = replace(TRUE, Term(".True"), Term(".False"))
            # A catch-all after the two bit cases leaves the atom tag
            # abstract. S.choose needs a concrete tag to reduce to Fault.
            # All non-bit outcomes have the same continuation here.
            failed = ["S.Fault{}"]
            for shape, fields in ATOMS.items():
                if shape != "Bit":
                    args = ",".join("_" for _ in fields)
                    failed.append(f"S.Good{{S.{shape}{{{args}}}}}")
            for patterns, value in ((["S.Good{S.Bit{True{}}}"], TRUE), (["S.Good{S.Bit{False{}}}"], off), (failed, FAULT)):
                proof = self.prove(*(self.simplify(replace(side, test, value)) for side in (left, right)))
                body += "".join(f"    case {pattern}: {proof}\n" for pattern in patterns)
            values, facts = self.scope((left, right), body)
            name = self.helper([*self.binders(values, facts), "+test: S.Value"], goal, body)
            return call(name, *values, *(n for n, _ in facts), self.text.show(test))
        return None

    def step(self, left, right):
        if self.plan.joined_scan and (proof := self.common_branch(left, right)):
            return proof
        for side in self.difference(left, right):
            chain = self.chain(side)
            last = chain[-1]
            if self.plan.joined_scan and (last.name == "Nat.cmp" or last.name.startswith("$")
                    and self.params.get(last.name[1:], "").replace(" ", "") == "List<&2,List<&2,Nat>>"):
                for t in reversed(chain):
                    if t.name in ("Semantics_3a_set__row", "Semantics_3a_rows", "Nat.cmp") and (edit := row_edit(self.book, t)):
                        after, lemma, args, facts = edit
                        return self.rewrite(left, right, t, after, call(lemma, *map(self.text.show, args), *facts))
            if last.name in self.TESTS:
                # Expanding a record can expose the same Boolean reply a
                # second time, after it was already decided on this path.
                if last in self.seen:
                    name, case, _ = self.seen[last]
                    return self.rewrite(left, right, last, Term("." + case), name)
                return self.split(left, right, last, "Bool", (".True", ".False"))
            if last.name in ("Goose_3a_descend", "Goose_3a_walk"):
                run = next(t for t in reversed(chain) if t.name == "Goose_3a_execute")
                return self.cases(left, right, run, "S.Value")
            if last.name.startswith("$") and self.params.get(last.name[1:]) == "G.Expr":
                run = next(t for t in reversed(chain) if t.name == "Goose_3a_execute")
                return self.cases(left, right, run, "S.Value")
            if last.name.startswith("$") and self.params.get(last.name[1:]) in ("S.Value", "S.Atom"):
                return self.cases(left, right, last, self.params[last.name[1:]])
        return super().step(left, right)

    def is_test(self, term):
        # Split a Boolean reply without enumerating every possible shape of the answer map.
        return super().is_test(term) or term.name in self.TESTS

    def cases(self, left, right, value, kind):
        for side in (left, right):
            self.text.count(side)
        goal = self.goal(*(replace(side, value, var("test")) for side in (left, right)), test=kind)
        shapes = {"Fault": [], "Good": ["S.Atom"]} if kind == "S.Value" else ATOMS
        body = "  match test:\n"
        for shape, types in shapes.items():
            names = []
            for ty in types:
                names.append(f"v{self.fresh}")
                self.params[names[-1]] = ty
                self.fresh += 1
            case = Term(f".Semantics_3a_{shape}", tuple(map(var, names)))
            self.path.append(f"a loop gives {shape};")
            proof = self.prove(*(self.simplify(replace(side, value, case)) for side in (left, right)))
            self.path.pop()
            body += f"    case S.{shape}{{{','.join('+' + n for n in names)}}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), f"+test: {kind}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(value))


def spelled(checked, plain, wanted, show, formal, proof):
    """Compare the two spellings of each tree before the caller runs its loops."""
    first, inputs, policy = map(show, checked.args)
    second = show(plain.args[0])
    formal += (f", +guard: S.Value, +left: G.Expr, +right: G.Expr,"
               f" same_guard: {{guard == {show(wanted)} : S.Value}},"
               f" same_left: {{left == {first} : G.Expr}}, same_right: {{right == {second} : G.Expr}}")

    def goal(value, a, b):
        x, y = (call("G.execute", tree, inputs, policy) for tree in (a, b))
        return f"{{decide(reached({value}),{x},{y}) == {y} : S.Value}}"

    proof = (f"%Equal.sym(S.Value,guard,{show(wanted)},same_guard) :\n    {goal('_', 'left', 'right')}\n"
             f"  %Equal.sym(G.Expr,left,{first},same_left) :\n    {goal(show(wanted), '_', 'right')}\n"
             f"  %Equal.sym(G.Expr,right,{second},same_right) :\n    {goal(show(wanted), first, '_')}\n  {proof}")
    return formal, goal("guard", "left", "right"), proof


def compare(plan, params, wanted, checked, plain, name="closed", *, nested=False, share=False, spell=False):
    """Prove `decide(present(wanted), checked, plain) == plain`."""
    search = Closed(plan, params, name)
    if plan.leading_walk:
        # Keep the same environment as entered_protected. Hiding a
        # record inside it forces the guard's entire first iteration.
        search.text.nameable = lambda _: False
    ranked = "Semantics_3a_frame__allowed" in plan.book.opaque
    if nested or ranked or plan.several_records:
        # A check with several open loops or records repeats the receiver and
        # its environment at every branch. Name those terms before joining.
        search.text.lighten()
        search.text.LONG = 188
        search.text.heavy = {
            **search.text.heavy, "Goose_3a_execute": "S.Value", "Semantics_3a_chain": "S.Value",
            "Semantics_3a_apply:pair": "S.Value", "Semantics_3a_member": "S.Value",
            ".Semantics_3a_Field": "S.Atom", "Semantics_3a_stage": "S.Value",
            "Goose_3a_descend": "G.Expr", "Goose_3a_walk": "G.Expr",
        }
        if ranked:
            search.text.heavy.update({
                "Semantics_3a_seq": "S.Value", "Semantics_3a_choose": "S.Value",
                "Semantics_3a_answer__rows": "List<&2,List<&2,Nat>>",
            })
    if plan.joined_scan:
        search.text.heavy.update({
            "Semantics_3a_choose": "S.Value", "Semantics_3a_seq": "S.Value", "Semantics_3a_chain": "S.Value",
            "Semantics_3a_binary__with": "S.Value", "Semantics_3a_update": "S.Value", "decide": "S.Value",
            "Semantics_3a_replaced": "List<&2,List<&2,Nat>>", "Semantics_3a_extend__cells": "List<&2,List<&2,Nat>>",
        })
        search.text.sharing = True
    if share:
        # A guard on a repeated call copies both continuations of the
        # caller. Give a shared name to the value and what waits for it.
        search.text.lighten()
        search.text.sharing = True
    present = Term("reached", (wanted,))
    whole = Term(DECIDE, (present, checked, plain))
    left, right = plan.normal(whole), plan.normal(plain)
    proof = search.prove(left, right)
    show = search.text.show
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    if share:
        # The raw executions still contain every occurrence of the calls.
        # Evaluate each once, before applying the case analysis on their values.
        evaluated = []
        values = []
        names = ", ".join(params)
        for side, run in (("guarded", checked), ("plain", plain)):
            value = show(plan.normal(run))
            values.append(value)
            evaluated += proof_unfolding.reached(f"{name}_{side}", params, *run.args, value,
                                                  plan.normal, show, once=True, share=True)
        a, b = values
        decided = lambda x, y: f"{{decide({show(present)}, {x}, {y}) == {y} : S.Value}}"
        proof = (f"%Equal.sym(S.Value,{show(checked)},{a},{name}_guarded({names})) :\n"
                 f"    {decided('_', show(plain))}\n"
                 f"  %Equal.sym(S.Value,{show(plain)},{b},{name}_plain({names})) :\n"
                 f"    {decided(a, '_')}\n  {proof}")
        search.helpers.extend(evaluated)
    if share or spell:
        # Keep the caller's scans abstract while comparing the two
        # spellings. Replaying a joined scan for every branch is too costly.
        formal, goal, proof = spelled(checked, plain, wanted, show, formal, proof)
    else:
        goal = f"{{{show(whole)} == {show(plain)} : S.Value}}"
    law = f"def {name}({formal}) ->\n  {goal}:\n  {proof}\n"
    return "\n\n".join([*search.text.definitions, *search.helpers, law])
