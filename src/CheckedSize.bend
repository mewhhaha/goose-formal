import Base
import ./Goose.bend as G
import ./SizeGraph.bend as A
import ./SizeClass.bend as D
import ./Semantics.bend as S
import ./SizeGuarded.bend as X
import ./SizeCheckQuery.bend as Q
import ./SizePlan.bend as P

# The guard sees the original table extents, even after earlier fields
# updated the type rows. Reuse the checked induction under any caller.
def size(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
         ok: {A.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(Q.tree(1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,i,env),S.Exact{}) ==
    D.result(S.Exact{},xs,ys,i) : S.Value}:
  +s = X.root(xs,ys)
  +a = D.traverse(True{},s,S.Exact{},xs,ys,D.At{i},D.Class0{})
  +b = D.run(s,S.Exact{},xs,ys,D.At{i},D.Class0{})
  +value = G.execute(Q.tree(1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,i,env),S.Exact{})
  Equal.trans(S.Value,value,D.value(xs,a),D.value(xs,b),
    Q.run(1n+S.rows(ys),1n+S.rows(xs),xs,ys,i,env),
    (%X.same(xs,ys,i,ok) : {D.value(xs,a) == D.value(xs,_) : S.Value} {==}))
