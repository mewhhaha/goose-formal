import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./TailCases.bend as Q
import ./TailRoot.bend as P
import ./TailRule.bend as R

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = R.result(R.Plain{S.Exact{}},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,P.model(xs,ys,id),Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def Laws.tail(xs,ys,id):
  P.model(xs,ys,id)

def Laws.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  %Q.outside(S.rows(ys),xs,ys,S.bits64(id),out) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  Laws.tail(xs,ys,id)

def Laws.cached(xs,ys,id,c,inside,narrow,hit):
  +xs = xs
  +ys = ys
  +id = id
  +c = c
  %Q.cached(S.rows(ys),xs,ys,S.bits64(id),c,inside,narrow,hit) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  Laws.tail(xs,ys,id)

def Laws.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  T.observe(xs,M.run(xs,ys,id),R.run(1n+S.rows(ys),R.Plain{S.Exact{}},xs,ys,i),Q.total(xs,ys,i,Q.entered(xs,ys,id,ok)),Laws.tail(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),Laws.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
