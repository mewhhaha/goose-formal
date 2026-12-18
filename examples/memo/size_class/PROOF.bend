import Base
import ./ClassAgreement.bend as Agreement
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C
import ./SizeResult.bend as R
import ./SizeSource.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  A.translation(xs,ys,id)

def L.classifies(xs,ys,id):
  A.exact(xs,ys,id)

def L.succeeds(xs,ys,id,ok):
  R.success(xs,ys,id,ok)

def L.cached(xs,ys,id,c,sign,valid,hit):
  R.cached(xs,ys,id,c,sign,valid,hit)

def L.preserves(q,xs,ys,id,stable):
  A.frame(q,xs,ys,id,stable)

def L.fresh(xs,ys,id,ok,valid):
  Agreement.agreement(xs,ys,id,ok,valid)

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  R.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
