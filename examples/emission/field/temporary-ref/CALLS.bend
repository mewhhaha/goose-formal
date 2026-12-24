import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./PROOF.bend as User
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./SearchCounter.bend as Q
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./Token.bend as T

# The conditions of the search and of the counter.
def rows() -> G.Expr:
  G.Binary{S.Le{},G.Length{G.Member{2n,23n}},G.Boundary{False{},63n}}

def number() -> G.Expr:
  G.Compute{S.Plus{},True{},G.Member{7n,9n},G.Integer{1n}}

def guarded(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {G.prepare(K.enforce(C.tree(),Requires.rules()),E.env(xs,B.low(64n,serial),t,B.low(64n,value))) == E.program(E.guard(rows(),E.lookup(t)),E.calling(E.guard(number(),E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value))))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))) : G.Expr}:
  {==}

def plain(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {G.prepare(C.tree(),E.env(xs,B.low(64n,serial),t,B.low(64n,value))) == E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))) : G.Expr}:
  E.prepared(xs,B.low(64n,serial),t,B.low(64n,value))

def first(a: Bool,+b: Bool,ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) -> {a == True{} : Bool}:
  match a b:
    case True{} _: {==}
    case False{} _: match ok:

def fits(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,yes: {User.fits(S.rows(t)) == True{} : Bool}) ->
  {G.execute(rows(),G.Bind{3n,S.word(B.low(64n,value)),G.Bind{2n,Q.entry(xs,B.low(64n,serial),t),E.env(xs,B.low(64n,serial),t,B.low(64n,value))}},S.Exact{}) == S.bit(True{}) : S.Value}:
  %yes : {G.execute(rows(),G.Bind{3n,S.word(B.low(64n,value)),G.Bind{2n,Q.entry(xs,B.low(64n,serial),t),E.env(xs,B.low(64n,serial),t,B.low(64n,value))}},S.Exact{}) == S.bit(_) : S.Value}
  {==}

def grows(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,+w: S.Value,yes: {User.grows(B.low(64n,serial)) == True{} : Bool}) ->
  {G.execute(number(),G.Bind{7n,Q.entry(xs,B.low(64n,serial),t),G.Bind{6n,w,E.env(xs,B.low(64n,serial),t,B.low(64n,value))}},S.Exact{}) == S.bit(True{}) : S.Value}:
  %yes : {G.execute(number(),G.Bind{7n,Q.entry(xs,B.low(64n,serial),t),G.Bind{6n,w,E.env(xs,B.low(64n,serial),t,B.low(64n,value))}},S.Exact{}) == S.bit(_) : S.Value}
  {==}

def allowed(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,+ok: {User.allowed(xs,serial,t) == S.bit(True{}) : S.Value}) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}) == G.eval(C.tree(),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),G.eval(C.tree(),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),
    E.evaluated(K.enforce(C.tree(),Requires.rules()),E.program(E.guard(rows(),E.lookup(t)),E.calling(E.guard(number(),E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value))))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{},G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),guarded(xs,serial,t,value),
      E.allows(rows(),number(),E.lookup(t),E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),xs,B.low(64n,serial),t,B.low(64n,value),
        fits(xs,serial,t,value,first(User.fits(S.rows(t)),User.grows(B.low(64n,serial)),T.yes(User.allowed(xs,serial,t),ok))),
        grows(xs,serial,t,value,G.execute(E.lookup(t),G.Bind{3n,S.word(B.low(64n,value)),G.Bind{2n,Q.entry(xs,B.low(64n,serial),t),E.env(xs,B.low(64n,serial),t,B.low(64n,value))}},S.Exact{}),User.countable(User.fits(S.rows(t)),User.grows(B.low(64n,serial)),T.yes(User.allowed(xs,serial,t),ok))))),
    Equal.sym(S.Value,G.eval(C.tree(),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),
      E.evaluated(C.tree(),E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{},G.execute(E.program(E.lookup(t),E.calling(E.counter(E.checked(),E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))),E.later(E.name(E.env(xs,B.low(64n,serial),t,B.low(64n,value))),E.copy(E.env(xs,B.low(64n,serial),t,B.low(64n,value)))))),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}),plain(xs,serial,t,value),{==})))

def Safety.calls(xs,serial,channels,value,ok):
  +xs = xs
  +serial = serial
  +t = channels
  +value = value
  %Equal.sym(G.Env,C.inputs(xs,serial,t,value),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),User.inputs(xs,serial,t,value)) :
    {G.eval(K.enforce(C.tree(),Requires.rules()),_,S.Exact{}) == G.eval(C.tree(),_,S.Exact{}) : S.Value}
  allowed(xs,serial,t,value,ok)
