import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Requires.bend as Requires
import ./SearchCounter.bend as Q
import ./SearchCounterModel.bend as User
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./Token.bend as T

# The conditions of the search and of the counter.
def rows() -> G.Expr:
  G.Binary{S.Le{},G.Length{G.Member{N.ref_owner(),23n}},G.Boundary{False{},63n}}

def number() -> G.Expr:
  G.Compute{S.Plus{},True{},G.Member{N.ref_counted(),9n},G.Integer{1n}}

def guarded(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.prepare(K.enforce(N.refer(),Requires.rules()),E.env(xs,n,t,x,up)) == E.program(E.guard(rows(),E.lookup(t)),E.calling(E.guard(number(),E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up)))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))) : G.Expr}:
  {==}

def plain(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.prepare(N.refer(),E.env(xs,n,t,x,up)) == E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))) : G.Expr}:
  E.prepared(xs,n,t,x,up)

def first(a: Bool,+b: Bool,ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) -> {a == True{} : Bool}:
  match a b:
    case True{} _: {==}
    case False{} _: match ok:

def fits(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,yes: {User.fits(S.rows(t)) == True{} : Bool}) ->
  {G.execute(rows(),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),E.env(xs,n,t,x,up)}},S.Exact{}) == S.bit(True{}) : S.Value}:
  %yes : {G.execute(rows(),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),E.env(xs,n,t,x,up)}},S.Exact{}) == S.bit(_) : S.Value}
  {==}

def grows(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+w: S.Value,yes: {User.grows(n) == True{} : Bool}) ->
  {G.execute(number(),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),w,E.env(xs,n,t,x,up)}},S.Exact{}) == S.bit(True{}) : S.Value}:
  %yes : {G.execute(number(),G.Bind{N.ref_counted(),Q.entry(xs,n,t),G.Bind{N.ref_found(),w,E.env(xs,n,t,x,up)}},S.Exact{}) == S.bit(_) : S.Value}
  {==}

def allowed(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+ok: {User.allowed(xs,n,t) == S.bit(True{}) : S.Value}) ->
  {G.eval(K.enforce(N.refer(),Requires.rules()),E.env(xs,n,t,x,up),S.Exact{}) == G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,G.eval(K.enforce(N.refer(),Requires.rules()),E.env(xs,n,t,x,up),S.Exact{}),G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))),E.env(xs,n,t,x,up),S.Exact{}),G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}),
    E.evaluated(K.enforce(N.refer(),Requires.rules()),E.program(E.guard(rows(),E.lookup(t)),E.calling(E.guard(number(),E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up)))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))),E.env(xs,n,t,x,up),S.Exact{},G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))),E.env(xs,n,t,x,up),S.Exact{}),guarded(xs,n,t,x,up),
      E.allows(rows(),number(),E.lookup(t),E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),xs,n,t,x,up,
        fits(xs,n,t,x,up,first(User.fits(S.rows(t)),User.grows(n),T.yes(User.allowed(xs,n,t),ok))),
        grows(xs,n,t,x,up,G.execute(E.lookup(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),E.env(xs,n,t,x,up)}},S.Exact{}),User.countable(User.fits(S.rows(t)),User.grows(n),T.yes(User.allowed(xs,n,t),ok))))),
    Equal.sym(S.Value,G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}),G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))),E.env(xs,n,t,x,up),S.Exact{}),
      E.evaluated(N.refer(),E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))),E.env(xs,n,t,x,up),S.Exact{},G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))),E.later(E.name(E.env(xs,n,t,x,up)),E.copy(E.env(xs,n,t,x,up))))),E.env(xs,n,t,x,up),S.Exact{}),plain(xs,n,t,x,up),{==})))
