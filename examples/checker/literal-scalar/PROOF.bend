import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./FloatTree.bend as F
import ./FloatTreeResult.bend as FR
import ./LiteralScalar.bend as T
import ./RowWalk.bend as Walk
import ./NumericRange.bend as NR
import ./Signed.bend as Z
import ./Visits.bend as V
import ./Token.bend as Tk
import ./Safety.bend as Safety
import ./LAWS.bend as Laws

# The numeric type query runs inside a call, with its record and type in
# bindings 5 and 6.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: loop(x)
    case G.If{c,y,n}: loop(n)
    case G.Let{s,x,t}: loop(t)
    case _: t

def code(k: Nat) -> G.Expr:
  Walk.part(loop(C.body2()),k)

def push(v: S.Value,e: G.Env) -> G.Env:
  G.Bind{9n,v,e}

# A tree that unrolls one call also enters the walk of the type query, which
# holds no call of its own. None is the type query of the function itself.
def inside(c: Maybe<&2,G.Expr>,w: G.Expr) -> G.Expr:
  match c:
    case None{}: w
    case Some{x}: G.plug(w,0n,x)

def trace(raw: Bool,c: Maybe<&2,G.Expr>,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}:
      w = G.walk(n,9n,code(0n),code(1n),code(2n),code(3n),code(4n))
      G.execute(inside(c,w),push(v,e),p)
    case False{}: M.scan2(n,G.lookup(e,5n),G.lookup(e,6n),G.lookup(e,7n),S.word(2n),G.lookup(e,8n),v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,5n),5n)

def width(e: G.Env) -> S.Value:
  S.member(G.lookup(e,7n),2n)

def step(+raw: Bool,+c: Maybe<&2,G.Expr>,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,c,1n+k,e,v,p) ==
   NR.turn(table(e),G.lookup(e,6n),width(e),G.lookup(e,8n),v,policy(raw,p),trace(raw,c,k,push(v,e),NR.step(v,policy(raw,p)),p)) : S.Value}:
  match raw c:
    case True{} None{}: {==}
    case True{} Some{x}: {==}
    case False{} _: {==}

def walk(+n: Nat,+raw: Bool,+c: Maybe<&2,G.Expr>,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,c,n,e,v,p) == NR.run(n,table(e),G.lookup(e,6n),width(e),G.lookup(e,8n),v,policy(raw,p)) : S.Value}:
  match n:
    case 0n:
      match raw c:
        case True{} None{}: {==}
        case True{} Some{x}: {==}
        case False{} _: {==}
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(k,raw,c,push(v,e),NR.step(v,q),p)
      %ih : {trace(raw,c,1n+k,e,v,p) == NR.turn(table(e),G.lookup(e,6n),width(e),G.lookup(e,8n),v,q,_) : S.Value}
      step(raw,c,k,e,v,p)

# The parts of the query before its loop.
def lookups(+r: S.Value,+id: S.Value,+e: G.Env,+p: S.Policy) -> G.Env:
  +v = L.row(r,5n,id)
  G.Bind{8n,F.first(v,p),G.Bind{8n,S.word(2n),G.Bind{7n,v,G.Bind{6n,id,G.Bind{5n,r,e}}}}}

# The captured trees run inside calls. With checks, every call to them,
# from the root or from themselves, first tests the entry condition.
def under(on: Bool,p: S.Policy) -> S.Policy:
  match on:
    case False{}: p
    case True{}: S.Exact{}

def enforced(on: Bool,+e: G.Expr) -> G.Expr:
  match on:
    case False{}: e
    case True{}: K.enforce(e,Q.rules())

def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Limited{_,_,x}}: x
    case _: G.Abort{}

def rule(rules: K.Rules,+id: Nat) -> G.Expr:
  match rules:
    case K.CheckCall{+target,pre,rest}: Bool.pick(G.Expr,Nat.is_eq(target,id),pre,rule(rest,id))
    case _: G.Abort{}

def admitted(on: Bool,+id: Nat,e: G.Expr) -> G.Expr:
  match on:
    case False{}: e
    case True{}: G.If{rule(Q.rules(),id),e,G.Abort{}}

def integers(+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> G.Env:
  G.Bind{14n,d,G.Bind{13n,i,G.Bind{12n,r,e}}}

def floats(+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> G.Env:
  G.Bind{20n,d,G.Bind{19n,i,G.Bind{18n,r,e}}}

def literal(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,S.seq(d,G.execute(admitted(on,4n,G.descend(n,0n,strip(enforced(on,C.body4())))),integers(r,i,d,e),p))))

def number_body(+on: Bool,+r: S.Value) -> G.Expr:
  G.expand(strip(enforced(on,C.body6())),G.Bind{18n,r,G.EmptyEnv{}})

def number(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,S.seq(d,G.execute(admitted(on,6n,G.descend(n,0n,number_body(on,r))),floats(r,i,d,e),p))))

def literals(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  L.trial(on,n,p,r,i,d)

def numbers(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  F.trial(F.Check{on,on},n,p,r,i,d)

def LiteralStep(+on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Type:
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{15n,v,integers(r,i,d,e)}
  +g : G.Env = G.Bind{16n,s,f}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  {literal(on,1n+k,p,r,i,d,e) == L.turned(on,p,r,i,d,literal(on,k,p,r,x,t,f),literal(on,k,p,r,y,t,f),literal(on,k,p,r,z,t,g)) : S.Value}

def literal_step(on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> LiteralStep(on,k,under(on,p),r,i,d,e):
  match on:
    case False{}: {==}
    case True{}: {==}

def literal_end(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {literal(on,0n,under(on,p),r,i,d,e) == literals(on,0n,under(on,p),r,i,d) : S.Value}:
  match on:
    case False{}: {==}
    case True{}: {==}

def literal_raw(+on: Bool,n: Nat,+q: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {literal(on,n,under(on,q),r,i,d,e) == literals(on,n,under(on,q),r,i,d) : S.Value}:
  match n:
    case 0n: literal_end(on,q,r,i,d,e)
    case 1n+ +k:
      +p = under(on,q)
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +f : G.Env = G.Bind{15n,v,integers(r,i,d,e)}
      +g : G.Env = G.Bind{16n,s,f}
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      +a = literal(on,1n+k,p,r,i,d,e)
      %literal_raw(on,k,q,r,x,t,f) : {a == L.turned(on,p,r,i,d,_,literals(on,k,p,r,y,t),literals(on,k,p,r,z,t)) : S.Value}
      %literal_raw(on,k,q,r,y,t,f) : {a == L.turned(on,p,r,i,d,literal(on,k,p,r,x,t,f),_,literals(on,k,p,r,z,t)) : S.Value}
      %literal_raw(on,k,q,r,z,t,g) : {a == L.turned(on,p,r,i,d,literal(on,k,p,r,x,t,f),literal(on,k,p,r,y,t,f),_) : S.Value}
      literal_step(on,k,q,r,i,d,e)

def literal_model(n: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep4(n,r,i,d) == L.walk(n,S.Exact{},r,i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      %literal_model(k,r,x,t) : {M.deep4(1n+k,r,i,d) == L.turn(p,r,i,d,_,L.walk(k,p,r,y,t),L.walk(k,p,r,z,t)) : S.Value}
      %literal_model(k,r,y,t) : {M.deep4(1n+k,r,i,d) == L.turn(p,r,i,d,M.deep4(k,r,x,t),_,L.walk(k,p,r,z,t)) : S.Value}
      %literal_model(k,r,z,t) : {M.deep4(1n+k,r,i,d) == L.turn(p,r,i,d,M.deep4(k,r,x,t),M.deep4(k,r,y,t),_) : S.Value}
      {==}

# One call, with the calls that it makes still in captured form.
def NumberStep(+on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Type:
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{21n,v,floats(r,i,d,e)}
  +g : G.Env = G.Bind{23n,S.member(s,2n),G.Bind{22n,s,f}}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  +id = L.child(v,10n)
  {number(on,1n+k,p,r,i,d,e) ==
   F.turned(on,p,r,i,d,F.asked(on,p,r,id),number(on,k,p,r,z,t,g),number(on,k,p,r,x,t,g),number(on,k,p,r,y,t,g),number(on,k,p,r,x,t,f),number(on,k,p,r,y,t,f)) : S.Value}

def number_plain(+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> NumberStep(False{},k,p,r,i,d,e):
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{21n,v,floats(r,i,d,e)}
  +g : G.Env = G.Bind{23n,S.member(s,2n),G.Bind{22n,s,f}}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  +id = L.child(v,10n)
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),True{},Some{G.descend(k,0n,number_body(False{},r))},lookups(r,id,g,p),F.first(u,p),p) :
    {number(False{},1n+k,p,r,i,d,e) == F.turned(False{},p,r,i,d,S.seq(r,S.seq(id,L.guard(False{},F.known(p,r,id),F.tests(p,id,u,_)))),number(False{},k,p,r,z,t,g),number(False{},k,p,r,x,t,g),number(False{},k,p,r,y,t,g),number(False{},k,p,r,x,t,f),number(False{},k,p,r,y,t,f)) : S.Value}
  {==}

def number_ruled(+k: Nat,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> NumberStep(True{},k,S.Exact{},r,i,d,e):
  +p : S.Policy = S.Exact{}
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{21n,v,floats(r,i,d,e)}
  +g : G.Env = G.Bind{23n,S.member(s,2n),G.Bind{22n,s,f}}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  +id = L.child(v,10n)
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),True{},Some{G.descend(k,0n,number_body(True{},r))},lookups(r,id,g,p),F.first(u,p),p) :
    {number(True{},1n+k,p,r,i,d,e) == F.turned(True{},p,r,i,d,S.seq(r,S.seq(id,L.guard(True{},F.known(p,r,id),F.tests(p,id,u,_)))),number(True{},k,p,r,z,t,g),number(True{},k,p,r,x,t,g),number(True{},k,p,r,y,t,g),number(True{},k,p,r,x,t,f),number(True{},k,p,r,y,t,f)) : S.Value}
  {==}

def number_step(on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> NumberStep(on,k,under(on,p),r,i,d,e):
  match on:
    case False{}: number_plain(k,p,r,i,d,e)
    case True{}: number_ruled(k,r,i,d,e)

def number_end(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> {number(on,0n,under(on,p),r,i,d,e) == numbers(on,0n,under(on,p),r,i,d) : S.Value}:
  match on:
    case False{}: {==}
    case True{}: {==}

def number_raw(+on: Bool,n: Nat,+q: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {number(on,n,under(on,q),r,i,d,e) == numbers(on,n,under(on,q),r,i,d) : S.Value}:
  match n:
    case 0n: number_end(on,q,r,i,d,e)
    case 1n+ +k:
      +p = under(on,q)
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +f : G.Env = G.Bind{21n,v,floats(r,i,d,e)}
      +g : G.Env = G.Bind{23n,S.member(s,2n),G.Bind{22n,s,f}}
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      +id = L.child(v,10n)
      %number_raw(on,k,q,r,x,t,g) : {number(on,1n+k,p,r,i,d,e) == F.turned(on,p,r,i,d,F.asked(on,p,r,id),numbers(on,k,p,r,z,t),_,numbers(on,k,p,r,y,t),numbers(on,k,p,r,x,t),numbers(on,k,p,r,y,t)) : S.Value}
      %number_raw(on,k,q,r,y,t,g) : {number(on,1n+k,p,r,i,d,e) == F.turned(on,p,r,i,d,F.asked(on,p,r,id),numbers(on,k,p,r,z,t),number(on,k,p,r,x,t,g),_,numbers(on,k,p,r,x,t),numbers(on,k,p,r,y,t)) : S.Value}
      %number_raw(on,k,q,r,x,t,f) : {number(on,1n+k,p,r,i,d,e) == F.turned(on,p,r,i,d,F.asked(on,p,r,id),numbers(on,k,p,r,z,t),number(on,k,p,r,x,t,g),number(on,k,p,r,y,t,g),_,numbers(on,k,p,r,y,t)) : S.Value}
      %number_raw(on,k,q,r,y,t,f) : {number(on,1n+k,p,r,i,d,e) == F.turned(on,p,r,i,d,F.asked(on,p,r,id),numbers(on,k,p,r,z,t),number(on,k,p,r,x,t,g),number(on,k,p,r,y,t,g),number(on,k,p,r,x,t,f),_) : S.Value}
      %number_raw(on,k,q,r,z,t,g) : {number(on,1n+k,p,r,i,d,e) == F.turned(on,p,r,i,d,F.asked(on,p,r,id),_,number(on,k,p,r,x,t,g),number(on,k,p,r,y,t,g),number(on,k,p,r,x,t,f),number(on,k,p,r,y,t,f)) : S.Value}
      number_step(on,k,q,r,i,d,e)

def number_model(n: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep1(n,r,i,d) == F.walk(n,S.Exact{},r,i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      +id = L.child(v,10n)
      +u = L.row(r,5n,id)
      +q = F.numeric(p,r,id)
      %number_model(k,r,x,t) : {M.deep1(1n+k,r,i,d) == F.turn(p,r,i,d,q,F.walk(k,p,r,z,t),_,F.walk(k,p,r,y,t),_,F.walk(k,p,r,y,t)) : S.Value}
      %number_model(k,r,y,t) : {M.deep1(1n+k,r,i,d) == F.turn(p,r,i,d,q,F.walk(k,p,r,z,t),M.deep1(k,r,x,t),_,M.deep1(k,r,x,t),_) : S.Value}
      %number_model(k,r,z,t) : {M.deep1(1n+k,r,i,d) == F.turn(p,r,i,d,q,_,M.deep1(k,r,x,t),M.deep1(k,r,y,t),M.deep1(k,r,x,t),M.deep1(k,r,y,t)) : S.Value}
      %walk(S.visits(S.member(r,5n)),False{},None{},lookups(r,id,G.EmptyEnv{},p),F.first(u,p),p) :
        {M.deep1(1n+k,r,i,d) == F.turn(p,r,i,d,S.seq(r,S.seq(id,F.tests(p,id,u,_))),M.deep1(k,r,z,t),M.deep1(k,r,x,t),M.deep1(k,r,y,t),M.deep1(k,r,x,t),M.deep1(k,r,y,t)) : S.Value}
      {==}

def start(+r: S.Value,+i: S.Value) -> G.Env:
  G.Bind{1n,i,G.Bind{0n,r,G.EmptyEnv{}}}

def source(+on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value) -> S.Value:
  G.eval(enforced(on,C.tree()),start(r,i),p)

def limit(+i: S.Value) -> Nat:
  S.allowed(64n,i)

# The type query, whose loop is still in captured form.
def kind(+on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value) -> S.Value:
  +id = T.typed(r,i)
  +u = L.row(r,5n,id)
  S.seq(r,S.seq(id,L.guard(on,F.known(p,r,id),
    F.tests(p,id,u,trace(True{},None{},S.visits(S.member(r,5n)),lookups(r,id,start(r,i),p),F.first(u,p),p)))))

def after(+on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value) -> G.Env:
  G.Bind{10n,kind(on,p,r,i),start(r,i)}

def shape(on: Bool,+q: S.Policy,+r: S.Value,+i: S.Value) ->
  {source(on,under(on,q),r,i) == S.choose(T.viewed(on,under(on,q),r,i),S.bit(True{}),T.decided(under(on,q),kind(on,under(on,q),r,i),
    literal(on,limit(i),under(on,q),r,i,S.word(0n),after(on,under(on,q),r,i)),number(on,limit(i),under(on,q),r,i,S.word(0n),after(on,under(on,q),r,i)))) : S.Value}:
  match on:
    case False{}: {==}
    case True{}: {==}

def answer(+on: Bool,+n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  T.value(on,p,r,i,literals(on,n,p,r,i,d),numbers(on,n,p,r,i,d))

def sourced(+on: Bool,+q: S.Policy,+r: S.Value,+i: S.Value) ->
  {source(on,under(on,q),r,i) == answer(on,limit(i),under(on,q),r,i,S.word(0n)) : S.Value}:
  +p = under(on,q)
  +n = limit(i)
  +d = S.word(0n)
  +e = after(on,p,r,i)
  +id = T.typed(r,i)
  +u = L.row(r,5n,id)
  +a = source(on,p,r,i)
  %literal_raw(on,n,q,r,i,d,e) : {a == T.value(on,p,r,i,_,numbers(on,n,p,r,i,d)) : S.Value}
  %number_raw(on,n,q,r,i,d,e) : {a == T.value(on,p,r,i,literal(on,n,p,r,i,d,e),_) : S.Value}
  %walk(S.visits(S.member(r,5n)),True{},None{},lookups(r,id,start(r,i),p),F.first(u,p),p) :
    {a == S.choose(T.viewed(on,p,r,i),S.bit(True{}),T.decided(p,S.seq(r,S.seq(id,L.guard(on,F.known(p,r,id),F.tests(p,id,u,_)))),
      literal(on,n,p,r,i,d,e),number(on,n,p,r,i,d,e))) : S.Value}
  shape(on,q,r,i)

# The model reads the type and calls the trees in the same way.
def modelled(+r: S.Value,+i: S.Value) -> {M.fn111899(r,i) == S.seq(r,S.seq(i,answer(False{},limit(i),S.Exact{},r,i,S.word(0n)))) : S.Value}:
  +p : S.Policy = S.Exact{}
  +n = limit(i)
  +d = S.word(0n)
  +id = T.typed(r,i)
  +u = L.row(r,5n,id)
  +a = M.fn111899(r,i)
  %literal_model(n,r,i,d) : {a == S.seq(r,S.seq(i,T.value(False{},p,r,i,_,numbers(False{},n,p,r,i,d)))) : S.Value}
  %number_model(n,r,i,d) : {a == S.seq(r,S.seq(i,T.value(False{},p,r,i,M.deep4(n,r,i,d),_))) : S.Value}
  %walk(S.visits(S.member(r,5n)),False{},None{},lookups(r,id,G.EmptyEnv{},p),F.first(u,p),p) :
    {a == S.seq(r,S.seq(i,S.choose(T.viewed(False{},p,r,i),S.bit(True{}),T.decided(p,S.seq(r,S.seq(id,F.tests(p,id,u,_))),M.deep4(n,r,i,d),M.deep1(n,r,i,d))))) : S.Value}
  {==}

# The parts of the entry condition: the node, its type and the rows that
# the trees visit.
def typing(+a: Bool,+b: Bool,+s: Bool,ok: {L.both(S.Exact{},L.either(S.Exact{},S.bit(a),S.bit(b)),S.bit(s)) == S.bit(True{}) : S.Value}) ->
  {L.either(S.Exact{},S.bit(a),S.bit(b)) == S.bit(True{}) : S.Value} & V.Yes(s):
  match a b s:
    case True{} _ True{}: ({==},{==})
    case False{} True{} True{}: ({==},{==})
    case True{} _ False{}: Empty.absurd({S.bit(True{}) == S.bit(True{}) : S.Value} & V.Yes(False{}),Tk.yes(S.bit(False{}),ok))
    case False{} True{} False{}: Empty.absurd({S.bit(True{}) == S.bit(True{}) : S.Value} & V.Yes(False{}),Tk.yes(S.bit(False{}),ok))
    case False{} False{} +s: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value} & V.Yes(s),Tk.yes(S.bit(False{}),ok))

def Entry(+in: Bool,+x: Nat,+n: Nat,+s: Bool) -> S.Value:
  +e : S.Policy = S.Exact{}
  +id = S.widen32(S.within(in,S.word(x)))
  L.both(e,L.both(e,S.bit(in),L.either(e,S.binary(S.SignedLe{},e,id,S.word(11n)),S.binary(S.Lt{},e,id,S.word(n)))),S.bit(s))

def Typed(+x: Nat,+n: Nat) -> Data:
  {S.choose(S.bit(Cmp.is_le(Z.compare(S.link(True{},x),11n))),S.bit(True{}),S.bit(Nat.is_lt(S.link(True{},x),n))) == S.bit(True{}) : S.Value}

def admits(+in: Bool,+x: Nat,+n: Nat,+s: Bool,ok: {Entry(in,x,n,s) == S.bit(True{}) : S.Value}) ->
  V.Yes(in) & Typed(x,n) & V.Yes(s):
  match in:
    case True{}: ({==},typing(Cmp.is_le(Z.compare(S.link(True{},x),11n)),Nat.is_lt(S.link(True{},x),n),s,ok))
    case False{}: Empty.absurd(V.Yes(False{}) & Typed(x,n) & V.Yes(s),Tk.yes(S.bit(False{}),ok))

def counted(+on: Bool,+z: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+calls: Nat,+enough: {66n == calls : Nat},
           +size: {Nat.sub(65n,z) == n : Nat},+at: {n == 1n+m : Nat},+deep: {Cmp.is_ge(Z.compare(z,0n)) == True{} : Bool},+in: V.Yes(Nat.is_lt(i,S.rows(xs))),
           +typed: Typed(S.cell(S.row_at(xs,i),10n),S.rows(ts)),+sel: FR.Sound(n,xs,ts,ys,i)) ->
  {answer(on,calls,S.Exact{},FR.record(xs,ts,ys),S.word(i),S.word(z)) == S.bit(T.scalar(n,xs,ts,ys,i)) : S.Value}:
  +e : S.Policy = S.Exact{}
  +r = FR.record(xs,ts,ys)
  +k = Nat.sub(65n,z)
  +full : FR.Sound(k,xs,ts,ys,i) = %Equal.sym(Nat,k,n,size) : FR.Sound(_,xs,ts,ys,i) sel
  T.answered(on,m,xs,ts,ys,i,in,%at : FR.Sound(_,xs,ts,ys,i) sel,
    literals(on,calls,e,r,S.word(i),S.word(z)),numbers(on,calls,e,r,S.word(i),S.word(z)),
    L.literal(n,xs,ys,i),F.number(n,xs,ts,ys,i),typed,
    %Equal.sym(S.Value,literals(on,calls,e,r,S.word(i),S.word(z)),literals(on,calls,e,LR.record(xs,ys),S.word(i),S.word(z)),
      T.same(calls,on,e,xs,ts,ys,S.word(i),S.word(z))) : {_ == S.bit(L.literal(n,xs,ys,i)) : S.Value}
    %size : {literals(on,calls,e,LR.record(xs,ys),S.word(i),S.word(z)) == S.bit(L.literal(_,xs,ys,i)) : S.Value}
    LR.anywhere(on,Nat.is_lt(z,65n),xs,ys,z,i,calls,enough,{==},deep,T.fewer(k,xs,ts,ys,S.enter(S.table(xs),i),full)),
    %size : {numbers(on,calls,e,r,S.word(i),S.word(z)) == S.bit(F.number(_,xs,ts,ys,i)) : S.Value}
    FR.anywhere(F.Check{on,on},Nat.is_lt(z,65n),xs,ts,ys,z,i,calls,enough,{==},deep,full))

def reads(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  S.walked(True{},65n,FR.routes(),FR.routes(),FR.record(xs,ts,ys),S.enter(S.table(xs),i))

def Meets(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  {G.eval(Q.entry(),start(FR.record(xs,ts,ys),S.word(i)),S.Exact{}) == S.bit(True{}) : S.Value}

def admitted_entry(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: Meets(xs,ts,ys,i)) ->
  V.Yes(Nat.is_lt(i,S.rows(xs))) & Typed(S.cell(S.row_at(xs,i),10n),S.rows(ts)) & V.Yes(reads(xs,ts,ys,i)):
  admits(Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),10n),S.rows(ts),reads(xs,ts,ys,i),ok)

def concluded(+on: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+calls: Nat,+enough: {66n == calls : Nat},
              parts: V.Yes(Nat.is_lt(i,S.rows(xs))) & Typed(S.cell(S.row_at(xs,i),10n),S.rows(ts)) & V.Yes(reads(xs,ts,ys,i))) ->
  {answer(on,calls,S.Exact{},FR.record(xs,ts,ys),S.word(i),S.word(0n)) == S.bit(T.scalar(65n,xs,ts,ys,i)) : S.Value}:
  (in,typed,sel) = parts
  counted(on,0n,65n,xs,ts,ys,i,64n,calls,enough,{==},{==},{==},in,typed,sel)

def answers(+on: Bool,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: Meets(xs,ts,ys,i)) ->
  {answer(on,limit(S.word(i)),S.Exact{},FR.record(xs,ts,ys),S.word(i),S.word(0n)) == S.bit(T.scalar(65n,xs,ts,ys,i)) : S.Value}:
  concluded(on,xs,ts,ys,i,limit(S.word(i)),LR.counted(i),admitted_entry(xs,ts,ys,i,ok))

def modelled_run(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+node: Nat) ->
  {M.run(xs,ts,ys,node) == S.predicate(answer(False{},limit(S.word(S.bits64(node))),S.Exact{},FR.record(xs,ts,ys),S.word(S.bits64(node)),S.word(0n))) : Maybe<&2,Bool>}:
  +i = S.word(S.bits64(node))
  +r = FR.record(xs,ts,ys)
  %Equal.sym(S.Value,M.fn111899(r,i),S.seq(r,S.seq(i,answer(False{},limit(i),S.Exact{},r,i,S.word(0n)))),modelled(r,i)) :
    {S.predicate(_) == S.predicate(answer(False{},limit(i),S.Exact{},r,i,S.word(0n))) : Maybe<&2,Bool>}
  {==}

def decided(+m: Maybe<&2,Bool>,+a: S.Value,+b: Bool,run: {m == S.predicate(a) : Maybe<&2,Bool>},ok: {a == S.bit(b) : S.Value}) ->
  {m == Some{b} : Maybe<&2,Bool>}:
  %ok : {m == S.predicate(_) : Maybe<&2,Bool>}
  run

def Laws.answered(xs,ts,ys,node,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +node = node
  +i = S.bits64(node)
  decided(M.run(xs,ts,ys,node),answer(False{},limit(S.word(i)),S.Exact{},FR.record(xs,ts,ys),S.word(i),S.word(0n)),T.scalar(65n,xs,ts,ys,i),
    modelled_run(xs,ts,ys,node),answers(False{},xs,ts,ys,i,ok))

# The two captures agree because both are the same calls.
def translation(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+node: Nat) ->
  {M.run(xs,ts,ys,node) == S.predicate(G.eval(C.tree(),C.inputs(xs,ts,ys,node),S.Exact{})) : Maybe<&2,Bool>}:
  +r = FR.record(xs,ts,ys)
  +i = S.word(S.bits64(node))
  %Equal.sym(S.Value,source(False{},S.Exact{},r,i),answer(False{},limit(i),S.Exact{},r,i,S.word(0n)),sourced(False{},S.Exact{},r,i)) :
    {M.run(xs,ts,ys,node) == S.predicate(_) : Maybe<&2,Bool>}
  modelled_run(xs,ts,ys,node)

def Safety.total(xs,ts,ys,node,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +node = node
  (T.scalar(65n,xs,ts,ys,S.bits64(node)),Laws.answered(xs,ts,ys,node,ok))

# One node, one type and one symbol, whose links all select row zero.
def Safety.satisfiable():
  ([Nil{}],([Nil{}],([Nil{}],(0n,{==}))))

# Both trees and the two other queries meet their conditions at each call.
def Safety.calls(xs,ts,ys,node,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +node = node
  +ok = ok
  +j = S.bits64(node)
  +r = FR.record(xs,ts,ys)
  +i = S.word(j)
  +e : S.Policy = S.Exact{}
  +want = S.bit(T.scalar(65n,xs,ts,ys,j))
  +x = answer(True{},limit(i),e,r,i,S.word(0n))
  +y = answer(False{},limit(i),e,r,i,S.word(0n))
  Equal.trans(S.Value,source(True{},e,r,i),x,source(False{},e,r,i),sourced(True{},e,r,i),
    Equal.trans(S.Value,x,want,source(False{},e,r,i),answers(True{},xs,ts,ys,j,ok),
      Equal.sym(S.Value,source(False{},e,r,i),want,
        Equal.trans(S.Value,source(False{},e,r,i),y,want,sourced(False{},e,r,i),answers(False{},xs,ts,ys,j,ok)))))
