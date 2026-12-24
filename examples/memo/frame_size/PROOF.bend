import Base
import ./Capture.bend as C
import ./FrameCases.bend as E
import ./FrameChecks.bend as H
import ./FrameRoot.bend as P
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./RegionCache.bend as W
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as U

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = R.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,P.model(xs,ys,id),Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def Laws.frame(xs,ys,id):
  P.model(xs,ys,id)

def Laws.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  %E.outside(xs,ys,S.bits64(id),out) : {M.run(xs,ys,id) == W.value(xs,_) : S.Value}
  Laws.frame(xs,ys,id)

def Laws.cached(xs,ys,id,inside,narrow,hit):
  +xs = xs
  +ys = ys
  +id = id
  %E.cached(xs,ys,S.bits64(id),inside,narrow,hit) : {M.run(xs,ys,id) == W.value(xs,_) : S.Value}
  Laws.frame(xs,ys,id)

def Laws.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  E.observe(xs,ys,E.bound(xs,ys,i),M.run(xs,ys,id),E.reply(U.Plain{S.Exact{}},xs,ys,i),E.total(xs,ys,i,H.entered(xs,ys,id,ok)),Laws.frame(xs,ys,id))

def answer(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,good: E.Output(xs,n,v)) -> (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (+w,+zs,same,_) = good
  (S.Pair{S.Word{w},D.record(xs,zs)},same)

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  answer(xs,E.bound(xs,ys,S.bits64(id)),M.run(xs,ys,id),Laws.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
