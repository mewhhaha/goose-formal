import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Model.bend as M
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./GuardModel.bend as H
import ./GuardRule.bend as F
import ./RunRule.bend as R
import ./RunModel.bend as B
import ./RunSource.bend as P
import ./RunTotal.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = R.result(S.Exact{},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,B.exact(xs,ys,id),
    Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def L.run(xs,ys,id):
  B.exact(xs,ys,id)

def L.negative(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  %A.negative(S.Exact{},xs,ys,S.bits64(id),out) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  L.run(xs,ys,id)

def L.missing(xs,ys,id,live,out):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +v = M.run(xs,ys,id)
  +sel = R.select(S.Exact{},xs,ys,S.row_at(ys,i))
  +r = Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),sel,X.Failed{})
  %out : {v == X.value(xs,Bool.pick(X.Reply,_,sel,X.Failed{})) : S.Value}
  %live : {v == X.value(xs,Bool.pick(X.Reply,_,X.Flagged{False{},ys},r)) : S.Value}
  L.run(xs,ys,id)

def L.skipped(xs,ys,id,live,inside,other):
  +xs = xs
  +ys = ys
  +id = id
  %A.skip(S.Exact{},xs,ys,S.bits64(id),live,inside,other) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  L.run(xs,ys,id)

def L.forwarded(xs,ys,id,live,inside,array,grow):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +k = S.cell(S.row_at(ys,i),1n)
  +child = M.callee0(S.Good{D.record(xs,ys)},S.word(k))
  %Equal.sym(S.Value,child,F.result(S.Exact{},xs,ys,k),H.raw(xs,ys,k)) :
    {M.run(xs,ys,id) == _ : S.Value}
  %A.forward(S.Exact{},xs,ys,i,live,inside,array,grow) : {M.run(xs,ys,id) == X.value(xs,_) : S.Value}
  L.run(xs,ys,id)

def L.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.observe(xs,M.run(xs,ys,id),R.run(S.Exact{},xs,ys,S.bits64(id)),
    A.total(xs,ys,id,ok),L.run(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

# Exercise the forwarding arm with a live child key.
def Safety.satisfiable():
  ([],[[5n,1n,0n,0n,0n,0n,0n,0n,0n,3n],[3n]],0n,{==})
