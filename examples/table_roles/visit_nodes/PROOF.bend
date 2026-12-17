import Base
import ./LAWS.bend as L
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Visit.bend as V
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./VisitSource.bend as P

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  P.translation(xs,ys,i)

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  R.value_result(Model.run(xs,ys,i),
    %Equal.sym(S.Value,Model.run(xs,ys,i),V.result(xs,ys,i),L.effect(xs,ys,i)) : R.Defined(_)
    P.safe(xs,ys,i,ok))

def Safety.satisfiable():
  ([[3n,1n],[1n,7n]],[[0n,5n]],0n,{==})

def nested() -> Bool:
  False{}
