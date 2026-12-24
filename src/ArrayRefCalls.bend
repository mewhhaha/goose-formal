import Base
import ./BINDINGS.bend as N
import ./ArrayRef.bend as A
import ./ArrayRefEntry.bend as L
import ./ArrayRefFirst.bend as Y
import ./ArrayRefSource.bend as R
import ./Bits.bend as B
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageGuard.bend as V
import ./ImageTypeExpr.bend as X
import ./ImageTypeFrame.bend as F
import ./ImageTypeRule.bend as W
import ./ImageTypeTotal.bend as T
import ./Requires.bend as Requires
import ./SearchCounter.bend as Q
import ./SearchCounterChecks.bend as M
import ./SearchCounterModel.bend as Z
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./SizePlan.bend as D

# Find an inserted check by the ordinal of its callee.
def precondition(rules: K.Rules,+index: Nat) -> G.Expr:
  match rules:
    case K.CheckCall{target,e,rest}: Bool.pick(G.Expr,Nat.is_eq(target,index),e,precondition(rest,index))
    case _: G.Abort{}

# The body with the condition of each callee in front of its call.
def query() -> G.Expr:
  precondition(Requires.rules(),1n)

def counted() -> G.Expr:
  precondition(Requires.rules(),9n)

def channel() -> G.Expr:
  precondition(Requires.rules(),14n)

def writer(+counter: G.Expr,+rest: G.Expr) -> G.Expr:
  G.Block{G.Let{57n,G.Call{9n,G.Let{43n,G.Name{1n},counter}},rest}}

def yes(+name: G.Expr,+copy: G.Expr) -> G.Expr:
  writer(G.If{counted(),Y.counter(Y.checked(),name,copy),G.Abort{}},Y.later(name,copy))

def no(+code: G.Expr) -> G.Expr:
  R.other(G.If{channel(),code,G.Abort{}})

def program() -> G.Expr:
  R.caller(V.guarded(query()),yes(N.naming(),N.copying()),no(K.enforce(N.refer(),Requires.rules())))

def referring(+t: List<&2,List<&2,Nat>>) -> G.Expr:
  E.program(E.guard(M.rows(),E.lookup(t)),E.calling(E.guard(M.number(),E.counter(E.checked(),Y.name(),Y.copy())),E.later(Y.name(),Y.copy())))

def writers(+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.expand(R.rest(yes(N.naming(),N.copying()),no(K.enforce(N.refer(),Requires.rules()))),G.Bind{42n,v,R.input(xs,ys,i,os,n,t,x)}) ==
   R.rest(yes(Y.name(),Y.copy()),no(referring(t))) : G.Expr}:
  {==}

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.prepare(program(),R.input(xs,ys,i,os,n,t,x)) ==
   R.caller(G.prepare(V.guarded(query()),F.input(xs,ys,i,R.input(xs,ys,i,os,n,t,x))),yes(Y.name(),Y.copy()),no(referring(t))) : G.Expr}:
  R.joined(V.guarded(query()),yes(N.naming(),N.copying()),no(K.enforce(N.refer(),Requires.rules())),R.input(xs,ys,i,os,n,t,x),
    G.prepare(V.guarded(query()),F.input(xs,ys,i,R.input(xs,ys,i,os,n,t,x))),R.rest(yes(Y.name(),Y.copy()),no(referring(t))),
    {==},{==},R.asked(V.guarded(query()),R.input(xs,ys,i,os,n,t,x),F.input(xs,ys,i,R.input(xs,ys,i,os,n,t,x)),{==},{==},{==},{==}),
    v => writers(v,xs,ys,i,os,n,t,x))

# A test that holds does not change the program behind it.
def opens(+c: G.Expr,+e: G.Expr,+at: G.Env,ok: {G.execute(c,at,S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(G.If{c,e,G.Abort{}},at,S.Exact{}) == G.execute(e,at,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.execute(c,at,S.Exact{}),S.bit(True{}),ok) : {S.choose(_,G.execute(e,at,S.Exact{}),S.Fault{}) == G.execute(e,at,S.Exact{}) : S.Value}
  {==}

def begins(+counter: G.Expr,+rest: G.Expr,+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {G.execute(writer(counter,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) ==
   S.bind(G.execute(counter,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}),+w => G.execute(rest,G.Bind{57n,w,R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{})) : S.Value}:
  {==}

def same(+a: G.Expr,+b: G.Expr,+rest: G.Expr,+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
         ok: {G.execute(a,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}) == G.execute(b,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}) : S.Value}) ->
  {G.execute(writer(a,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) == G.execute(writer(b,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.execute(writer(a,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}),S.bind(G.execute(a,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}),+w => G.execute(rest,G.Bind{57n,w,R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{})),begins(a,rest,p,v,xs,ys,i,os,n,t,x)) :
    {_ == G.execute(writer(b,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(a,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}),G.execute(b,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}),ok) :
    {S.bind(_,+w => G.execute(rest,G.Bind{57n,w,R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{})) == G.execute(writer(b,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) : S.Value}
  Equal.sym(S.Value,G.execute(writer(b,rest),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}),S.bind(G.execute(b,G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}),+w => G.execute(rest,G.Bind{57n,w,R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{})),begins(b,rest,p,v,xs,ys,i,os,n,t,x))

def grows(+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,ok: {Z.grows(n) == True{} : Bool}) ->
  {G.execute(counted(),G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}) == S.bit(True{}) : S.Value}:
  %ok : {G.execute(counted(),G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},S.Exact{}) == S.bit(_) : S.Value}
  {==}

def first(+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
          +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat},ok: {Z.grows(n) == True{} : Bool}) ->
  {G.execute(yes(Y.name(),Y.copy()),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) == A.beside(S.Good{p},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))) : S.Value}:
  R.spelled(yes(Y.name(),Y.copy()),writer(G.If{counted(),Y.counter(Y.checked(),Y.name(),Y.copy()),G.Abort{}},Y.later(Y.name(),Y.copy())),R.scope(p,v,xs,ys,i,os,n,t,x),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{},A.beside(S.Good{p},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))),{==},{==},
    Equal.trans(S.Value,G.execute(writer(G.If{counted(),Y.counter(Y.checked(),Y.name(),Y.copy()),G.Abort{}},Y.later(Y.name(),Y.copy())),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}),G.execute(writer(Y.counter(Y.checked(),Y.name(),Y.copy()),Y.later(Y.name(),Y.copy())),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}),A.beside(S.Good{p},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))),
      same(G.If{counted(),Y.counter(Y.checked(),Y.name(),Y.copy()),G.Abort{}},Y.counter(Y.checked(),Y.name(),Y.copy()),Y.later(Y.name(),Y.copy()),p,v,xs,ys,i,os,n,t,x,
        opens(counted(),Y.counter(Y.checked(),Y.name(),Y.copy()),G.Bind{43n,Q.entry(os,n,t),R.scope(p,v,xs,ys,i,os,n,t,x)},grows(p,v,xs,ys,i,os,n,t,x,ok))),
      R.spelled(writer(Y.counter(Y.checked(),Y.name(),Y.copy()),Y.later(Y.name(),Y.copy())),R.one(),R.scope(p,v,xs,ys,i,os,n,t,x),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{},A.beside(S.Good{p},A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x))),{==},{==},R.stores(p,v,xs,ys,i,os,n,t,x,fn,fx))))

def meets(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,ok: {Z.allowed(os,n,t) == S.bit(True{}) : S.Value}) ->
  {G.execute(channel(),E.env(os,n,t,x,up),S.Exact{}) == S.bit(True{}) : S.Value}:
  ok

def unrolled(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env) ->
  {G.prepare(K.enforce(N.refer(),Requires.rules()),E.env(os,n,t,x,up)) == referring(t) : G.Expr}:
  M.guarded(os,n,t,x,up)

def refers(+code: G.Expr,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+b: S.Value,
           shape: {G.prepare(K.enforce(N.refer(),Requires.rules()),E.env(os,n,t,x,up)) == code : G.Expr},
           done: {G.eval(K.enforce(N.refer(),Requires.rules()),E.env(os,n,t,x,up),S.Exact{}) == b : S.Value},
           ok: {Z.allowed(os,n,t) == S.bit(True{}) : S.Value}) ->
  {G.execute(G.If{channel(),code,G.Abort{}},E.env(os,n,t,x,up),S.Exact{}) == b : S.Value}:
  Equal.trans(S.Value,G.execute(G.If{channel(),code,G.Abort{}},E.env(os,n,t,x,up),S.Exact{}),G.execute(code,E.env(os,n,t,x,up),S.Exact{}),b,
    opens(channel(),code,E.env(os,n,t,x,up),meets(os,n,t,x,up,ok)),
    (%shape : {G.execute(_,E.env(os,n,t,x,up),S.Exact{}) == b : S.Value} done))

def second(+p: S.Atom,+v: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
           +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat},+ok: {Z.allowed(os,n,t) == S.bit(True{}) : S.Value}) ->
  {G.execute(no(referring(t)),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) == A.beside(S.Good{p},N.answer(Q.entry(os,n,t),S.word(x))) : S.Value}:
  %refers(referring(t),os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x),N.answer(Q.entry(os,n,t),S.word(x)),unrolled(os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x)),
     Equal.trans(S.Value,G.eval(K.enforce(N.refer(),Requires.rules()),E.env(os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x)),S.Exact{}),G.eval(N.refer(),E.env(os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x)),S.Exact{}),
       N.answer(Q.entry(os,n,t),S.word(x)),M.allowed(os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x),ok),
       Equal.sym(S.Value,N.answer(Q.entry(os,n,t),S.word(x)),G.eval(N.refer(),E.env(os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x)),S.Exact{}),Z.translation(os,n,t,x,R.scope(p,v,xs,ys,i,os,n,t,x),fn,fx))),ok) :
    {G.execute(no(referring(t)),R.scope(p,v,xs,ys,i,os,n,t,x),S.Exact{}) == A.beside(S.Good{p},_) : S.Value}
  R.called(G.If{channel(),referring(t),G.Abort{}},p,v,xs,ys,i,os,n,t,x,S.Exact{})

def asks(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,ok: {T.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.eval(V.guarded(query()),F.input(xs,ys,i,env),S.Exact{}) == W.result(S.Exact{},xs,ys,i) : S.Value}:
  V.evaluate(query(),xs,ys,i,env,{==},{==},{==},ok)

def value(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Value:
  A.selected(W.run(S.Exact{},xs,ys,i),xs,A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x)))

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
          +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat},+image: {T.allowed(xs,ys,i) == True{} : Bool},+writes: {Z.allowed(os,n,t) == S.bit(True{}) : S.Value}) ->
  {G.eval(program(),R.input(xs,ys,i,os,n,t,x),S.Exact{}) == value(xs,ys,i,os,n,t,x) : S.Value}:
  R.evaluated(program(),R.input(xs,ys,i,os,n,t,x),S.Exact{},R.caller(G.prepare(V.guarded(query()),F.input(xs,ys,i,R.input(xs,ys,i,os,n,t,x))),yes(Y.name(),Y.copy()),no(referring(t))),
    value(xs,ys,i,os,n,t,x),prepared(xs,ys,i,os,n,t,x),
    R.selects(G.prepare(V.guarded(query()),F.input(xs,ys,i,R.input(xs,ys,i,os,n,t,x))),yes(Y.name(),Y.copy()),no(referring(t)),W.run(S.Exact{},xs,ys,i),xs,ys,i,os,n,t,x,S.Exact{},
      A.fits(S.safe(S.Plus{},63n,n,1n),A.stored(os,n,t,x)),N.answer(Q.entry(os,n,t),S.word(x)),
      asks(xs,ys,i,R.input(xs,ys,i,os,n,t,x),image),
      p => v => first(p,v,xs,ys,i,os,n,t,x,fn,fx,L.grows(os,n,t,writes)),
      p => v => second(p,v,xs,ys,i,os,n,t,x,fn,fx,writes)))

def calls(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
          +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat},+ok: {L.admits(xs,ys,i,os,n,t) == S.bit(True{}) : S.Value}) ->
  {G.eval(program(),R.input(xs,ys,i,os,n,t,x),S.Exact{}) == G.eval(R.program(),R.input(xs,ys,i,os,n,t,x),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,G.eval(program(),R.input(xs,ys,i,os,n,t,x),S.Exact{}),value(xs,ys,i,os,n,t,x),G.eval(R.program(),R.input(xs,ys,i,os,n,t,x),S.Exact{}),
    exact(xs,ys,i,os,n,t,x,fn,fx,L.image(xs,ys,i,os,n,t,ok),L.writes(xs,ys,i,os,n,t,ok)),
    Equal.sym(S.Value,G.eval(R.program(),R.input(xs,ys,i,os,n,t,x),S.Exact{}),value(xs,ys,i,os,n,t,x),R.exact(xs,ys,i,os,n,t,x,fn,fx)))
