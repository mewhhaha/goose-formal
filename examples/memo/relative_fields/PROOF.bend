import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as L
import ./Model.bend as M
import ./RelativeAgree.bend as A
import ./RelativeCases.bend as P
import ./RelativeEntry.bend as E
import ./RelativeRule.bend as Q
import ./RelativeSource.bend as W
import ./RelativeTotal.bend as U
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageRule.bend as R

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+own: Bool) ->
  {M.run(xs,ys,id,own) == G.eval(C.tree(),C.inputs(xs,ys,id,own),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id,own),S.Exact{})
  +r = Q.result(own,S.Exact{},xs,ys,id)
  Equal.trans(S.Value,M.run(xs,ys,id,own),r,v,A.model(own,xs,ys,id),Equal.sym(S.Value,v,r,W.source(own,S.Exact{},xs,ys,id)))

def L.relative(xs,ys,id,own):
  A.model(own,xs,ys,id)

# Replace the reply of the rule by the one a case selects.
def replied(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,
            ok: {Q.run(R.plan(xs,ys),own,S.Exact{},False{},xs,ys,D.At{i}) == r : X.Reply}) ->
  {M.run(xs,ys,i,own) == X.value(xs,r) : S.Value}:
  %ok : {M.run(xs,ys,i,own) == X.value(xs,_) : S.Value}
  L.relative(xs,ys,i,own)

def L.outside(xs,ys,id,own,out):
  +xs = xs
  +ys = ys
  +id = id
  replied(own,xs,ys,id,X.Flagged{False{},ys},P.outside(R.plan(xs,ys),own,S.Exact{},xs,ys,id,{==},out))

def L.cached(xs,ys,id,own,c,inside,narrow,hit):
  +xs = xs
  +ys = ys
  +id = id
  +own = own
  +c = c
  replied(own,xs,ys,id,X.Flagged{Nat.is_eq(D.size(c),1n),ys},
    P.cached(R.plan(xs,ys),own,S.Exact{},xs,ys,id,c,{==},inside,narrow,hit))

def L.missed(xs,ys,id,own,inside,narrow,miss):
  +xs = xs
  +ys = ys
  +id = id
  +own = own
  +links : Nat = 1n+S.rows(xs)
  +sub = S.schedule(S.rows(ys),links)
  replied(own,xs,ys,id,P.searched(sub,S.passes(S.rows(xs),sub),own,S.Exact{},xs,ys,id),
    P.missed(sub,S.passes(S.rows(xs),sub),own,S.Exact{},xs,ys,id,inside,narrow,miss))

def L.succeeds(xs,ys,id,own,ok):
  +xs = xs
  +ys = ys
  +id = id
  +own = own
  T.observe(xs,M.run(xs,ys,id,own),Q.run(R.plan(xs,ys),own,S.Exact{},False{},xs,ys,D.At{id}),
    U.total(own,xs,ys,id,E.checked(xs,ys,id,own,ok)),L.relative(xs,ys,id,own))

def Safety.total(xs,ys,id,own,ok):
  +xs = xs
  +ys = ys
  +id = id
  +own = own
  T.answer(xs,M.run(xs,ys,id,own),L.succeeds(xs,ys,id,own,ok))

# A fixed array of integers reaches the call on its element.
def Safety.satisfiable():
  ([],[[3n],[5n,0n,0n,0n,0n,0n,0n,0n,0n,0n]],1n,True{},{==})
