import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./LiteralTree.bend as L
import ./LiteralResult.bend as LR
import ./BottomTree.bend as T
import ./BottomResult.bend as R
import ./Visits.bend as V
import ./Safety.bend as Safety
import ./LAWS.bend as Laws

def strip(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.LimitedRows{_,_,x}}: x
    case _: G.Abort{}

def body() -> G.Expr:
  strip(C.tree())

def env(+r: S.Value,+i: S.Value,e: G.Env) -> G.Env:
  G.Bind{1n,i,G.Bind{0n,r,e}}

def rec(n: Nat,p: S.Policy,+r: S.Value,+i: S.Value,e: G.Env) -> S.Value:
  S.seq(r,S.seq(i,G.execute(G.descend(n,0n,body()),env(r,i,e),p)))

# One level of the captured tree is one step of the walk.
def raw(n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+e: G.Env) -> {rec(n,p,r,i,e) == T.walk(n,p,r,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +v = L.row(r,4n,i)
      +f : G.Env = G.Bind{2n,v,env(r,i,e)}
      +x = L.child(v,5n)
      +y = L.child(v,8n)
      +z = L.child(v,9n)
      %raw(k,p,r,x,f) : {rec(1n+k,p,r,i,e) == T.turn(p,r,i,_,T.walk(k,p,r,y),T.walk(k,p,r,z)) : S.Value}
      %raw(k,p,r,y,f) : {rec(1n+k,p,r,i,e) == T.turn(p,r,i,rec(k,p,r,x,f),_,T.walk(k,p,r,z)) : S.Value}
      %raw(k,p,r,z,f) : {rec(1n+k,p,r,i,e) == T.turn(p,r,i,rec(k,p,r,x,f),rec(k,p,r,y,f),_) : S.Value}
      {==}

def model(n: Nat,+r: S.Value,+i: S.Value) -> {M.deep0(n,r,i) == T.walk(n,S.Exact{},r,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +v = L.row(r,4n,i)
      +x = L.child(v,5n)
      +y = L.child(v,8n)
      +z = L.child(v,9n)
      %model(k,r,x) : {M.deep0(1n+k,r,i) == T.turn(p,r,i,_,T.walk(k,p,r,y),T.walk(k,p,r,z)) : S.Value}
      %model(k,r,y) : {M.deep0(1n+k,r,i) == T.turn(p,r,i,M.deep0(k,r,x),_,T.walk(k,p,r,z)) : S.Value}
      %model(k,r,z) : {M.deep0(1n+k,r,i) == T.turn(p,r,i,M.deep0(k,r,x),M.deep0(k,r,y),_) : S.Value}
      {==}

def Laws.answered(xs,ys,node,ok):
  +xs = xs
  +ys = ys
  +i = node
  +r = LR.record(xs,ys)
  +n : Nat = 1n+S.rows(xs)
  +want : Maybe<&2,Bool> = Some{T.bottom(n,xs,ys,i)}
  %Equal.sym(S.Value,M.deep0(n,r,S.word(i)),T.walk(n,S.Exact{},r,S.word(i)),model(n,r,S.word(i))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  %Equal.sym(S.Value,T.walk(n,S.Exact{},r,S.word(i)),S.bit(T.bottom(n,xs,ys,i)),
    R.total(S.rows(xs),xs,ys,i,V.visited(True{},S.walked(False{},S.rows(xs),R.routes(),R.routes(),r,S.enter(S.table(xs),i)),ok))) :
    {S.predicate(_) == want : Maybe<&2,Bool>}
  {==}

# The two captures agree because both are the same walk.
def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+node: Nat) ->
  {M.run(xs,ys,node) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,node),S.Exact{})) : Maybe<&2,Bool>}:
  +i = S.word(node)
  +r = LR.record(xs,ys)
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(S.Value,M.deep0(n,r,i),T.walk(n,S.Exact{},r,i),model(n,r,i)) :
    {S.predicate(_) == S.predicate(rec(n,S.Exact{},r,i,G.EmptyEnv{})) : Maybe<&2,Bool>}
  %Equal.sym(S.Value,rec(n,S.Exact{},r,i,G.EmptyEnv{}),T.walk(n,S.Exact{},r,i),raw(n,S.Exact{},r,i,G.EmptyEnv{})) :
    {S.predicate(T.walk(n,S.Exact{},r,i)) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ys,node,ok):
  +xs = xs
  +ys = ys
  +node = node
  (T.bottom(1n+S.rows(xs),xs,ys,node),Laws.answered(xs,ys,node,ok))

# One node of no kind that the check follows, and no symbols.
def Safety.satisfiable():
  ([Nil{}],(Nil{},(0n,{==})))
