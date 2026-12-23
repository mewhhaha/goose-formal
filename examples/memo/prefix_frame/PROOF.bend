import Base
import ./Capture.bend as C
import ./CloneCases.bend as A
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./PrefixAgree.bend as Agree
import ./PrefixCases.bend as B
import ./PrefixEntry.bend as E
import ./PrefixRule.bend as R
import ./PrefixSource.bend as P
import ./PrefixTotal.bend as U
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = R.result(S.Exact{},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,Agree.model(xs,ys,id),
    Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def Laws.frame(xs,ys,id):
  Agree.model(xs,ys,id)

# Restate the model through one case of the rule.
def project(+v: S.Value,+xs: List<&2,List<&2,Nat>>,+r: X.Reply,+t: X.Reply,
            first: {v == X.value(xs,r) : S.Value},same: {r == t : X.Reply}) ->
  {v == X.value(xs,t) : S.Value}:
  %same : {v == X.value(xs,_) : S.Value}
  first

def queried(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == X.value(xs,R.query(S.Exact{},xs,ys,S.bits64(id),B.fields(R.plan(xs,ys),xs))) : S.Value}:
  project(M.run(xs,ys,id),xs,R.run(R.plan(xs,ys),S.Exact{},xs,ys,D.At{S.bits64(id)}),
    R.query(S.Exact{},xs,ys,S.bits64(id),B.fields(R.plan(xs,ys),xs)),Agree.model(xs,ys,id),
    B.opened(S.rows(ys),S.rows(xs),xs,ys,S.bits64(id)))

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+hit: Maybe<&2,D.Class>,
             inside: {X.outside(S.bits64(id),ys) == False{} : Bool},valid: A.Valid(ys,S.bits64(id)),
             cached: {R.lookup(ys,S.bits64(id)) == hit : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == X.value(xs,X.select(ys,hit,B.body(xs,ys,S.bits64(id),B.fields(R.plan(xs,ys),xs)))) : S.Value}:
  +i = S.bits64(id)
  +r = B.body(xs,ys,i,B.fields(R.plan(xs,ys),xs))
  project(M.run(xs,ys,id),xs,R.query(S.Exact{},xs,ys,i,B.fields(R.plan(xs,ys),xs)),X.select(ys,hit,r),
    queried(xs,ys,id),B.selected(ys,i,r,hit,inside,valid,cached))

def Laws.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +r = B.body(xs,ys,i,B.fields(R.plan(xs,ys),xs))
  project(M.run(xs,ys,id),xs,R.query(S.Exact{},xs,ys,i,B.fields(R.plan(xs,ys),xs)),X.Flagged{False{},ys},
    queried(xs,ys,id),B.skipped(ys,i,
      Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),X.select(ys,R.lookup(ys,i),r),X.Failed{}),out))

def Laws.cached(xs,ys,id,c,inside,valid,hit):
  selected(xs,ys,id,Some{c},inside,valid,hit)

def Laws.missed(xs,ys,id,inside,valid,miss):
  selected(xs,ys,id,None{},inside,valid,miss)

def Laws.small(xs,ys,id,c,zs,inside,valid,miss,sized,below):
  +xs = xs
  +ys = ys
  +id = id
  +c = c
  +zs = zs
  +i = S.bits64(id)
  +walk = R.plan(xs,ys)
  +size = X.classify(xs,ys,i,S.Exact{})
  %B.small(xs,i,size,c,zs,B.fields(walk,xs),sized,below) : {M.run(xs,ys,id) == X.value(xs,R.commit(i,_)) : S.Value}
  selected(xs,ys,id,None{},inside,valid,miss)

def Laws.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.observe(xs,M.run(xs,ys,id),R.run(R.plan(xs,ys),S.Exact{},xs,ys,D.At{S.bits64(id)}),
    U.total(xs,ys,S.bits64(id),E.checked(xs,ys,id,ok)),Agree.model(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),Laws.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
