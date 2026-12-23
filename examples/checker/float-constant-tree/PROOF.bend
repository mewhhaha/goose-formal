import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./FloatTree.bend as T
import ./RowWalk.bend as Walk
import ./NumericRange.bend as NR
import ./Signed.bend as Z
import ./Visits.bend as V
import ./FloatTreeResult.bend as R
import ./Safety.bend as Safety
import ./LAWS.bend as Laws

# The numeric type query runs inside a call, with its record and type in
# bindings 7 and 8.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: loop(x)
    case G.If{c,y,n}: loop(n)
    case G.Let{s,x,t}: loop(t)
    case _: t

def code(k: Nat) -> G.Expr:
  Walk.part(loop(C.body2()),k)

def push(v: S.Value,e: G.Env) -> G.Env:
  G.Bind{11n,v,e}

# Unrolling one call also enters the walk, which holds no call of its own.
def trace(raw: Bool,+c: G.Expr,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}:
      w = G.walk(n,11n,code(0n),code(1n),code(2n),code(3n),code(4n))
      G.execute(G.plug(w,0n,c),push(v,e),p)
    case False{}: M.scan1(n,G.lookup(e,7n),G.lookup(e,8n),G.lookup(e,9n),S.word(2n),G.lookup(e,10n),v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,7n),5n)

def width(e: G.Env) -> S.Value:
  S.member(G.lookup(e,9n),2n)

def step(+raw: Bool,+c: G.Expr,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,c,1n+k,e,v,p) ==
   NR.turn(table(e),G.lookup(e,8n),width(e),G.lookup(e,10n),v,policy(raw,p),trace(raw,c,k,push(v,e),NR.step(v,policy(raw,p)),p)) : S.Value}:
  match raw:
    case True{}: {==}
    case False{}: {==}

def walk(+n: Nat,+raw: Bool,+c: G.Expr,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,c,n,e,v,p) == NR.run(n,table(e),G.lookup(e,8n),width(e),G.lookup(e,10n),v,policy(raw,p)) : S.Value}:
  match n:
    case 0n:
      match raw:
        case True{}: {==}
        case False{}: {==}
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(k,raw,c,push(v,e),NR.step(v,q),p)
      %ih : {trace(raw,c,1n+k,e,v,p) == NR.turn(table(e),G.lookup(e,8n),width(e),G.lookup(e,10n),v,q,_) : S.Value}
      step(raw,c,k,e,v,p)

# The parts of the query before its loop.
def lookups(+r: S.Value,+id: S.Value,+e: G.Env,+p: S.Policy) -> G.Env:
  +v = L.row(r,5n,id)
  G.Bind{10n,T.first(v,p),G.Bind{10n,S.word(2n),G.Bind{9n,v,G.Bind{8n,id,G.Bind{7n,r,e}}}}}

def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Limited{_,_,x}}: x
    case _: G.Abort{}

def env(+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> G.Env:
  G.Bind{2n,d,G.Bind{1n,i,G.Bind{0n,r,e}}}

# The captured query, with or without a check of the type query's entry
# condition before each call.
def tree(on: Bool) -> G.Expr:
  match on:
    case False{}: C.tree()
    case True{}: K.enforce(C.tree(),Q.rules())

def body(+on: Bool,+r: S.Value) -> G.Expr:
  G.expand(strip(tree(on)),G.Bind{0n,r,G.EmptyEnv{}})

def rec(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,S.seq(d,G.execute(G.descend(n,0n,body(on,r)),env(r,i,d,e),p))))

def walked(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  T.trial(T.Check{on,False{}},n,p,r,i,d)

# One call, with the calls that it makes still in captured form.
def Unrolled(+on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Type:
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{3n,v,env(r,i,d,e)}
  +g : G.Env = G.Bind{5n,S.member(s,2n),G.Bind{4n,s,f}}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  +id = L.child(v,10n)
  {rec(on,1n+k,p,r,i,d,e) ==
   T.turned(False{},p,r,i,d,T.asked(on,p,r,id),rec(on,k,p,r,z,t,g),rec(on,k,p,r,x,t,g),rec(on,k,p,r,y,t,g),rec(on,k,p,r,x,t,f),rec(on,k,p,r,y,t,f)) : S.Value}

def plain(+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Unrolled(False{},k,p,r,i,d,e):
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{3n,v,env(r,i,d,e)}
  +g : G.Env = G.Bind{5n,S.member(s,2n),G.Bind{4n,s,f}}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  +id = L.child(v,10n)
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),True{},G.descend(k,0n,body(False{},r)),lookups(r,id,g,p),T.first(u,p),p) :
    {rec(False{},1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,S.seq(r,S.seq(id,L.guard(False{},T.known(p,r,id),T.tests(p,id,u,_)))),rec(False{},k,p,r,z,t,g),rec(False{},k,p,r,x,t,g),rec(False{},k,p,r,y,t,g),rec(False{},k,p,r,x,t,f),rec(False{},k,p,r,y,t,f)) : S.Value}
  {==}

def ruled(+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Unrolled(True{},k,p,r,i,d,e):
  +t = L.next(d,p)
  +v = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(v,11n))
  +f : G.Env = G.Bind{3n,v,env(r,i,d,e)}
  +g : G.Env = G.Bind{5n,S.member(s,2n),G.Bind{4n,s,f}}
  +x = L.child(v,7n)
  +y = L.child(v,8n)
  +z = S.widen32(L.column(r,s,8n))
  +id = L.child(v,10n)
  +u = L.row(r,5n,id)
  %walk(S.visits(S.member(r,5n)),True{},G.descend(k,0n,body(True{},r)),lookups(r,id,g,p),T.first(u,p),p) :
    {rec(True{},1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,S.seq(r,S.seq(id,L.guard(True{},T.known(p,r,id),T.tests(p,id,u,_)))),rec(True{},k,p,r,z,t,g),rec(True{},k,p,r,x,t,g),rec(True{},k,p,r,y,t,g),rec(True{},k,p,r,x,t,f),rec(True{},k,p,r,y,t,f)) : S.Value}
  {==}

def unrolled(on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> Unrolled(on,k,p,r,i,d,e):
  match on:
    case False{}: plain(k,p,r,i,d,e)
    case True{}: ruled(k,p,r,i,d,e)

def ended(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) -> {rec(on,0n,p,r,i,d,e) == walked(on,0n,p,r,i,d) : S.Value}:
  match on:
    case False{}: {==}
    case True{}: {==}

def raw(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {rec(on,n,p,r,i,d,e) == walked(on,n,p,r,i,d) : S.Value}:
  match n:
    case 0n: ended(on,p,r,i,d,e)
    case 1n+ +k:
      +t = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +f : G.Env = G.Bind{3n,v,env(r,i,d,e)}
      +g : G.Env = G.Bind{5n,S.member(s,2n),G.Bind{4n,s,f}}
      +x = L.child(v,7n)
      +y = L.child(v,8n)
      +z = S.widen32(L.column(r,s,8n))
      +id = L.child(v,10n)
      %raw(on,k,p,r,x,t,g) : {rec(on,1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,T.asked(on,p,r,id),walked(on,k,p,r,z,t),_,walked(on,k,p,r,y,t),walked(on,k,p,r,x,t),walked(on,k,p,r,y,t)) : S.Value}
      %raw(on,k,p,r,y,t,g) : {rec(on,1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,T.asked(on,p,r,id),walked(on,k,p,r,z,t),rec(on,k,p,r,x,t,g),_,walked(on,k,p,r,x,t),walked(on,k,p,r,y,t)) : S.Value}
      %raw(on,k,p,r,x,t,f) : {rec(on,1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,T.asked(on,p,r,id),walked(on,k,p,r,z,t),rec(on,k,p,r,x,t,g),rec(on,k,p,r,y,t,g),_,walked(on,k,p,r,y,t)) : S.Value}
      %raw(on,k,p,r,y,t,f) : {rec(on,1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,T.asked(on,p,r,id),walked(on,k,p,r,z,t),rec(on,k,p,r,x,t,g),rec(on,k,p,r,y,t,g),rec(on,k,p,r,x,t,f),_) : S.Value}
      %raw(on,k,p,r,z,t,g) : {rec(on,1n+k,p,r,i,d,e) == T.turned(False{},p,r,i,d,T.asked(on,p,r,id),_,rec(on,k,p,r,x,t,g),rec(on,k,p,r,y,t,g),rec(on,k,p,r,x,t,f),rec(on,k,p,r,y,t,f)) : S.Value}
      unrolled(on,k,p,r,i,d,e)

def model(n: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep0(n,r,i,d) == T.walk(n,S.Exact{},r,i,d) : S.Value}:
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
      +q = T.numeric(p,r,id)
      %model(k,r,x,t) : {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,q,T.walk(k,p,r,z,t),_,T.walk(k,p,r,y,t),_,T.walk(k,p,r,y,t)) : S.Value}
      %model(k,r,y,t) : {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,q,T.walk(k,p,r,z,t),M.deep0(k,r,x,t),_,M.deep0(k,r,x,t),_) : S.Value}
      %model(k,r,z,t) : {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,q,_,M.deep0(k,r,x,t),M.deep0(k,r,y,t),M.deep0(k,r,x,t),M.deep0(k,r,y,t)) : S.Value}
      %walk(S.visits(S.member(r,5n)),False{},G.Abort{},lookups(r,id,G.EmptyEnv{},p),T.first(u,p),p) :
        {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,S.seq(r,S.seq(id,T.tests(p,id,u,_))),M.deep0(k,r,z,t),M.deep0(k,r,x,t),M.deep0(k,r,y,t),M.deep0(k,r,x,t),M.deep0(k,r,y,t)) : S.Value}
      {==}

def Laws.answered(xs,ts,ys,node,depth,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +ok = ok
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = R.record(xs,ts,ys)
  +n = S.allowed(64n,S.word(i))
  +want : Maybe<&2,Bool> = Some{T.number(Nat.sub(65n,d),xs,ts,ys,i)}
  +deep = Cmp.is_ge(Z.compare(d,0n))
  +sound = S.walked(True{},Nat.sub(65n,d),R.routes(),R.routes(),r,S.enter(S.table(xs),i))
  %Equal.sym(S.Value,M.deep0(n,r,S.word(i),S.word(d)),T.walk(n,S.Exact{},r,S.word(i),S.word(d)),model(n,r,S.word(i),S.word(d))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  %Equal.sym(S.Value,T.walk(n,S.Exact{},r,S.word(i),S.word(d)),S.bit(T.number(Nat.sub(65n,d),xs,ts,ys,i)),
    R.anywhere(T.none(),Nat.is_lt(d,65n),xs,ts,ys,d,i,n,LR.counted(i),{==},V.deep(deep,sound,ok),V.visited(deep,sound,ok))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  {==}

# The two captures agree because both are the same walk.
def translation(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+node: Nat,+depth: Nat) ->
  {M.run(xs,ts,ys,node,depth) == S.predicate(G.eval(C.tree(),C.inputs(xs,ts,ys,node,depth),S.Exact{})) : Maybe<&2,Bool>}:
  +i = S.word64(node)
  +d = S.word64(depth)
  +r = R.record(xs,ts,ys)
  +n = S.allowed(64n,i)
  %Equal.sym(S.Value,M.deep0(n,r,i,d),walked(False{},n,S.Exact{},r,i,d),model(n,r,i,d)) :
    {S.predicate(_) == S.predicate(rec(False{},n,S.Exact{},r,i,d,G.EmptyEnv{})) : Maybe<&2,Bool>}
  %Equal.sym(S.Value,rec(False{},n,S.Exact{},r,i,d,G.EmptyEnv{}),walked(False{},n,S.Exact{},r,i,d),raw(False{},n,S.Exact{},r,i,d,G.EmptyEnv{})) :
    {S.predicate(walked(False{},n,S.Exact{},r,i,d)) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ts,ys,node,depth,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +node = node
  +depth = depth
  (T.number(Nat.sub(65n,S.bits64(depth)),xs,ts,ys,S.bits64(node)),Laws.answered(xs,ts,ys,node,depth,ok))

# One node, one type and one symbol, whose links all select row zero.
def Safety.satisfiable():
  ([Nil{}],([Nil{}],([Nil{}],(0n,(0n,{==})))))

# Every node that a query reaches has a type in range, so the condition of
# the type query holds at each of its calls.
def Safety.calls(xs,ts,ys,node,depth,ok):
  +xs = xs
  +ts = ts
  +ys = ys
  +ok = ok
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = R.record(xs,ts,ys)
  +m = Nat.sub(65n,d)
  +n = S.allowed(64n,S.word(i))
  +want = S.bit(T.number(m,xs,ts,ys,i))
  +deep = Cmp.is_ge(Z.compare(d,0n))
  +sound = S.walked(True{},m,R.routes(),R.routes(),r,S.enter(S.table(xs),i))
  +at = V.deep(deep,sound,ok)
  +sel = V.visited(deep,sound,ok)
  +e : G.Env = G.EmptyEnv{}
  %Equal.sym(S.Value,rec(True{},n,S.Exact{},r,S.word(i),S.word(d),e),walked(True{},n,S.Exact{},r,S.word(i),S.word(d)),raw(True{},n,S.Exact{},r,S.word(i),S.word(d),e)) :
    {_ == rec(False{},n,S.Exact{},r,S.word(i),S.word(d),e) : S.Value}
  %Equal.sym(S.Value,rec(False{},n,S.Exact{},r,S.word(i),S.word(d),e),walked(False{},n,S.Exact{},r,S.word(i),S.word(d)),raw(False{},n,S.Exact{},r,S.word(i),S.word(d),e)) :
    {walked(True{},n,S.Exact{},r,S.word(i),S.word(d)) == _ : S.Value}
  %Equal.sym(S.Value,walked(True{},n,S.Exact{},r,S.word(i),S.word(d)),want,
    R.anywhere(T.Check{True{},False{}},Nat.is_lt(d,65n),xs,ts,ys,d,i,n,LR.counted(i),{==},at,sel)) : {_ == walked(False{},n,S.Exact{},r,S.word(i),S.word(d)) : S.Value}
  Equal.sym(S.Value,walked(False{},n,S.Exact{},r,S.word(i),S.word(d)),want,
    R.anywhere(T.none(),Nat.is_lt(d,65n),xs,ts,ys,d,i,n,LR.counted(i),{==},at,sel))
