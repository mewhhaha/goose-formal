import Base
import ./Capture.bend as C
import ./CloneCases.bend as A
import ./CloneDepth.bend as L
import ./CloneEntry.bend as E
import ./CloneModel.bend as B
import ./CloneRule.bend as R
import ./CloneSource.bend as P
import ./CloneTotal.bend as U
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+depth: Nat) ->
  {M.run(xs,ys,id,depth) == G.eval(C.tree(),C.inputs(xs,ys,id,depth),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id,depth),S.Exact{})
  +r = R.result(S.Exact{},xs,ys,S.bits64(id),S.bits64(depth))
  Equal.trans(S.Value,M.run(xs,ys,id,depth),r,v,B.exact(xs,ys,id,depth),
    Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id,depth)))

def Laws.clone(xs,ys,id,depth):
  B.exact(xs,ys,id,depth)

def project(+v: S.Value,+xs: List<&2,List<&2,Nat>>,+r: X.Reply,+t: X.Reply,
            first: {v == X.value(xs,r) : S.Value},same: {r == t : X.Reply}) ->
  {v == X.value(xs,t) : S.Value}:
  %same : {v == X.value(xs,_) : S.Value}
  first

def Laws.outside(xs,ys,id,depth,out):
  +xs = xs
  +ys = ys
  +id = id
  +depth = depth
  +s = R.plan(xs,ys)
  +i = S.bits64(id)
  +d = S.bits64(depth)
  project(M.run(xs,ys,id,depth),xs,A.reply(s,xs,ys,i,d),X.Flagged{False{},ys},Laws.clone(xs,ys,id,depth),
    A.skipped(s,xs,ys,i,d,A.full(xs,ys),out))

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+depth: Nat,+c: Maybe<&2,D.Class>,
             inside: {X.outside(S.bits64(id),ys) == False{} : Bool},valid: A.Valid(ys,S.bits64(id)),
             hit: {R.lookup(ys,S.bits64(id)) == c : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id,depth) == X.value(xs,X.select(ys,c,A.after(R.plan(xs,ys),xs,S.bits64(id),S.bits64(depth),
    A.image(xs,ys,S.bits64(id))))) : S.Value}:
  +s = R.plan(xs,ys)
  +i = S.bits64(id)
  +d = S.bits64(depth)
  project(M.run(xs,ys,id,depth),xs,A.reply(s,xs,ys,i,d),X.select(ys,c,A.after(s,xs,i,d,A.image(xs,ys,i))),
    Laws.clone(xs,ys,id,depth),A.selected(s,xs,ys,i,d,c,A.full(xs,ys),inside,valid,hit))

def Laws.cached(xs,ys,id,depth,c,inside,valid,hit):
  selected(xs,ys,id,depth,Some{c},inside,valid,hit)

def Laws.root(xs,ys,id,inside,valid,miss):
  +xs = xs
  +ys = ys
  +id = id
  +s = R.plan(xs,ys)
  +i = S.bits64(id)
  +r = A.image(xs,ys,i)
  project(M.run(xs,ys,id,0n),xs,A.after(s,xs,i,0n,r),A.publish(i,A.decision(s,xs,i,0n,r)),
    selected(xs,ys,id,0n,None{},inside,valid,miss),A.zero(s,xs,i,r))

def Laws.nested(xs,ys,id,depth,nonzero,inside,valid,miss):
  +xs = xs
  +ys = ys
  +id = id
  +depth = depth
  +s = R.plan(xs,ys)
  +i = S.bits64(id)
  +d = S.bits64(depth)
  +r = A.image(xs,ys,i)
  project(M.run(xs,ys,id,depth),xs,A.after(s,xs,i,d,r),Bool.pick(X.Reply,L.cut(d),A.forced(r),A.decision(s,xs,i,d,r)),
    selected(xs,ys,id,depth,None{},inside,valid,miss),A.unchanged(s,xs,i,d,r,nonzero))

def Laws.limit(xs,ys,id,inside,valid,miss):
  +xs = xs
  +ys = ys
  +id = id
  +s = R.plan(xs,ys)
  +i = S.bits64(id)
  +r = A.image(xs,ys,i)
  project(M.run(xs,ys,id,64n),xs,A.after(s,xs,i,64n,r),A.decision(s,xs,i,64n,r),
    selected(xs,ys,id,64n,None{},inside,valid,miss),A.limit(s,xs,i,r))

def Laws.cutoff(xs,ys,id,b,zs,inside,valid,miss,reached):
  +xs = xs
  +ys = ys
  +id = id
  +b = b
  +zs = zs
  +s = R.plan(xs,ys)
  +i = S.bits64(id)
  +v = M.run(xs,ys,id,65n)
  project(v,xs,A.after(s,xs,i,65n,X.Flagged{b,zs}),X.Flagged{True{},zs},
    %reached : {v == X.value(xs,A.after(s,xs,i,65n,_)) : S.Value}
    selected(xs,ys,id,65n,None{},inside,valid,miss),A.late(s,xs,zs,i,b))

def Laws.succeeds(xs,ys,id,depth,ok):
  +xs = xs
  +ys = ys
  +id = id
  +depth = depth
  +i = S.bits64(id)
  +d = S.bits64(depth)
  T.observe(xs,M.run(xs,ys,id,depth),A.reply(R.plan(xs,ys),xs,ys,i,d),
    U.total(xs,ys,i,depth,E.checked(xs,ys,id,depth,ok)),Laws.clone(xs,ys,id,depth))

def Safety.total(xs,ys,id,depth,ok):
  +xs = xs
  +ys = ys
  +id = id
  +depth = depth
  T.answer(xs,M.run(xs,ys,id,depth),Laws.succeeds(xs,ys,id,depth,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,0n,{==})
