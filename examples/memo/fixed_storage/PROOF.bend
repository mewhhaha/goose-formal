import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageAgree.bend as A
import ./StorageCases.bend as Q
import ./StorageEntry.bend as E
import ./StorageRule.bend as R
import ./StorageSource.bend as P
import ./StorageTotal.bend as U

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = R.result(S.Exact{},xs,ys,id)
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,A.model(xs,ys,id),Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def Laws.storage(xs,ys,id):
  A.model(xs,ys,id)

def Laws.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  %Q.outside(R.plan(xs,ys),S.Exact{},xs,ys,id,{==},out) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  Laws.storage(xs,ys,id)

def Laws.cached(xs,ys,id,c,inside,narrow,hit):
  +xs = xs
  +ys = ys
  +id = id
  +c = c
  %Q.cached(R.plan(xs,ys),S.Exact{},xs,ys,id,c,{==},inside,narrow,hit) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  Laws.storage(xs,ys,id)

def Laws.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.observe(xs,M.run(xs,ys,id),U.run(R.plan(xs,ys),xs,ys,D.At{id}),U.total(xs,ys,id,E.checked(xs,ys,id,ok)),Laws.storage(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),Laws.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
