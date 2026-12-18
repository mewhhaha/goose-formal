import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Contracts.bend as K
import ./Requires.bend as T
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./ImageTypeFrame.bend as F
import ./SizePlan.bend as P
import ./MemoRows.bend as M
import ./SizeBounds.bend as B
import ./SizeGraph.bend as A
import ./SizeCheckWrite.bend as W
import ./ImageCheck.bend as I

# Follow the caller after insertion of its callee guards. The branch
# computing the size can also replace the owner passed to the search.
def program() -> G.Expr:
  K.enforce(N.classify(),T.rules())

def caller(a: G.Expr,b: G.Expr) -> G.Expr:
  F.plug(program(),a,b)

def read(p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.choose(M.valid(Nat.is_lt(i,S.rows(ys)),B.small(i)),X.read(p,ys,i),S.Fault{})

def base(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env) -> G.Env:
  G.Bind{N.type_answer(),S.bit(False{}),G.Bind{N.type_kind(),X.kind(ys,i),
    G.Bind{N.type_hit(),read(p,ys,i),F.input(xs,ys,i,env)}}}

def save(+i: Nat,decision: S.Value) -> S.Value:
  S.chain(decision,+q => S.bind(S.second(q),+r => S.bind(S.first(q),+b =>
    S.chain(S.choose(b,W.put(r,i,2n,2n),W.put(r,i,2n,1n)),+out => X.pair(b,out)))))

def select(+i: Nat,+r: S.Value,+v: S.Value,+k: S.Value,open: S.Value,
           size: S.Value,search: X.Search()) -> S.Value:
  S.bind(v,+code => S.choose(S.binary(S.Ne{},S.Exact{},code,S.word(0n)),X.pair(X.eq(code,2n),r),
    S.bind(k,+tag => save(i,X.branch(r,tag,open,size,search)))))

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,size: S.Value,search: X.Search()) -> S.Value:
  +r = P.input(xs,ys)
  S.choose(X.guard(i,ys),X.pair(S.bit(False{}),r),
    select(i,r,read(S.Exact{},ys,i),X.kind(ys,i),X.array(ys,i),size,search))

def size(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env,code: G.Expr) -> S.Value:
  S.choose(S.bit(A.allowed(xs,ys,i)),
    G.execute(code,P.environment(xs,ys,i,base(p,xs,ys,i,env)),p),S.Fault{})

def execute(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+b: G.Expr) ->
  {G.execute(caller(a,b),F.input(xs,ys,i,env),S.Exact{}) ==
    run(xs,ys,i,size(S.Exact{},xs,ys,i,env,a),F.search(S.Exact{},i,base(S.Exact{},xs,ys,i,env),I.marked(b))) : S.Value}:
  {==}
