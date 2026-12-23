import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./TableWalks.bend as A
import ./TableWalksSource.bend as P
import ./TableWalksSafety.bend as E

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})
  Equal.trans(S.Value,M.run(xs,ys,i),A.result(xs,ys,i),goose,P.model(xs,ys,i),
    Equal.sym(S.Value,goose,A.result(xs,ys,i),P.source(xs,ys,i,S.Exact{})))

def L.endpoints(xs,ys,i):
  P.model(xs,ys,i)

def Safety.total(xs,ys,i,ok):
  +out = A.result(xs,ys,i)
  %Equal.sym(S.Value,M.run(xs,ys,i),out,P.model(xs,ys,i)) : E.Total(_)
  E.total(xs,ys,i,ok)

def Safety.satisfiable():
  ([[0n,0n,0n]],[[0n,0n,0n]],0n,{==})
