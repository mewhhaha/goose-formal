import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./LiteralTree.bend as T
import ./LiteralResult.bend as LR
import ./Signed.bend as Z
import ./Visits.bend as V
import ./Safety.bend as Safety
import ./LAWS.bend as L

def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.Limited{_,_,x}}: x
    case _: G.Abort{}

def body() -> G.Expr:
  strip(C.tree())

def env(+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> G.Env:
  G.Bind{2n,d,G.Bind{1n,i,G.Bind{0n,r,e}}}

def rec(n: Nat,p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,S.seq(d,G.execute(G.descend(n,0n,body()),env(r,i,d,e),p))))

def raw(n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+e: G.Env) ->
  {rec(n,p,r,i,d,e) == T.walk(n,p,r,i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +t = T.next(d,p)
      +v = T.row(r,4n,i)
      +s = T.row(r,11n,T.child(v,11n))
      +f : G.Env = G.Bind{3n,v,env(r,i,d,e)}
      +g : G.Env = G.Bind{4n,s,f}
      +x = T.child(v,7n)
      +y = T.child(v,8n)
      +z = S.widen32(T.column(r,s,8n))
      %raw(k,p,r,x,t,f) : {rec(1n+k,p,r,i,d,e) == T.turn(p,r,i,d,_,T.walk(k,p,r,y,t),T.walk(k,p,r,z,t)) : S.Value}
      %raw(k,p,r,y,t,f) : {rec(1n+k,p,r,i,d,e) == T.turn(p,r,i,d,rec(k,p,r,x,t,f),_,T.walk(k,p,r,z,t)) : S.Value}
      %raw(k,p,r,z,t,g) : {rec(1n+k,p,r,i,d,e) == T.turn(p,r,i,d,rec(k,p,r,x,t,f),rec(k,p,r,y,t,f),_) : S.Value}
      {==}

def model(n: Nat,+r: S.Value,+i: S.Value,+d: S.Value) ->
  {M.deep0(n,r,i,d) == T.walk(n,S.Exact{},r,i,d) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +t = T.next(d,p)
      +v = T.row(r,4n,i)
      +s = T.row(r,11n,T.child(v,11n))
      +x = T.child(v,7n)
      +y = T.child(v,8n)
      +z = S.widen32(T.column(r,s,8n))
      %model(k,r,x,t) : {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,_,T.walk(k,p,r,y,t),T.walk(k,p,r,z,t)) : S.Value}
      %model(k,r,y,t) : {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,M.deep0(k,r,x,t),_,T.walk(k,p,r,z,t)) : S.Value}
      %model(k,r,z,t) : {M.deep0(1n+k,r,i,d) == T.turn(p,r,i,d,M.deep0(k,r,x,t),M.deep0(k,r,y,t),_) : S.Value}
      {==}

def L.answered(xs,ys,node,depth,ok):
  +xs = xs
  +ys = ys
  +ok = ok
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = LR.record(xs,ys)
  +n = S.allowed(64n,S.word(i))
  +want : Maybe<&2,Bool> = Some{T.literal(Nat.sub(65n,d),xs,ys,i)}
  +deep = Cmp.is_ge(Z.compare(d,0n))
  +sound = S.walked(True{},Nat.sub(65n,d),LR.routes(),LR.routes(),r,S.enter(S.table(xs),i))
  %Equal.sym(S.Value,M.deep0(n,r,S.word(i),S.word(d)),T.walk(n,S.Exact{},r,S.word(i),S.word(d)),model(n,r,S.word(i),S.word(d))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  %Equal.sym(S.Value,T.walk(n,S.Exact{},r,S.word(i),S.word(d)),S.bit(T.literal(Nat.sub(65n,d),xs,ys,i)),
    LR.anywhere(False{},Nat.is_lt(d,65n),xs,ys,d,i,n,LR.counted(i),{==},V.deep(deep,sound,ok),V.visited(deep,sound,ok))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  {==}

# The two captures agree because both are the same walk.
def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+node: Nat,+depth: Nat) ->
  {M.run(xs,ys,node,depth) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,node,depth),S.Exact{})) : Maybe<&2,Bool>}:
  +i = S.word64(node)
  +d = S.word64(depth)
  +r = LR.record(xs,ys)
  +n = S.allowed(64n,i)
  %Equal.sym(S.Value,M.deep0(n,r,i,d),T.walk(n,S.Exact{},r,i,d),model(n,r,i,d)) :
    {S.predicate(_) == S.predicate(rec(n,S.Exact{},r,i,d,G.EmptyEnv{})) : Maybe<&2,Bool>}
  %Equal.sym(S.Value,rec(n,S.Exact{},r,i,d,G.EmptyEnv{}),T.walk(n,S.Exact{},r,i,d),raw(n,S.Exact{},r,i,d,G.EmptyEnv{})) :
    {S.predicate(T.walk(n,S.Exact{},r,i,d)) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ys,node,depth,ok):
  +xs = xs
  +ys = ys
  +node = node
  +depth = depth
  (T.literal(Nat.sub(65n,S.bits64(depth)),xs,ys,S.bits64(node)),L.answered(xs,ys,node,depth,ok))

# One node and one symbol, whose links all select row zero.
def Safety.satisfiable():
  ([Nil{}],([Nil{}],(0n,(0n,{==}))))
