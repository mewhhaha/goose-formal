import Base
import ./Capture.bend as C
import ./FrameAgreement.bend as Answer
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameChecks.bend as H
import ./FrameCold.bend as Cold
import ./FrameInvariant.bend as Inv
import ./FrameReadback.bend as Read
import ./FrameOutcome.bend as O
import ./FramePosted.bend as Post
import ./FrameRetry.bend as A
import ./FrameRoot.bend as P
import ./FrameProbe.bend as Probe
import ./StorageGraph.bend as Graph
import ./FrameRule.bend as R
import ./FrameFresh.bend as Fresh
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./RegionCache.bend as W
import ./RegionGraphFrame.bend as T
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as B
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

def repeat(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,proof: A.Twice(xs,ys,S.bits64(id))) ->
  (&w:Nat -> (&zs:U.Rows() ->
    {M.run(xs,ys,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {M.run(xs,zs,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value})):
  (+w,+zs,first,next) = proof
  +i = S.bits64(id)
  +answer : S.Value = S.Good{S.Pair{S.Word{w},D.record(xs,zs)}}
  (w,zs,
    Equal.trans(S.Value,M.run(xs,ys,id),R.result(U.Plain{S.Exact{}},xs,ys,i),answer,Laws.frame(xs,ys,id),first),
    Equal.trans(S.Value,M.run(xs,zs,id),R.result(U.Plain{S.Exact{}},xs,zs,i),answer,Laws.frame(xs,zs,id),next))

def Laws.retry(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  repeat(xs,ys,id,A.admitted(xs,ys,S.bits64(id),H.entered(xs,ys,id,ok)))

def Laws.cold_start(xs,ys,id,inside,narrow):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +empty = Cold.table(ys)
  +blank = Cold.blank(ys,i)
  first : {M.run(xs,empty,id) == W.value(xs,E.miss(xs,empty,i)) : S.Value} =
    %Inv.miss(xs,ys,i,inside,narrow) : {M.run(xs,empty,id) == W.value(xs,_) : S.Value}
    Laws.frame(xs,empty,id)
  (Inv.empty(xs,ys),blank,Fresh.uncached(empty,i,blank),first)

def Published(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) -> Type:
  Answer.Publication(~M.run,xs,ys,id,S.bits64(id))

def Agrees(+xs: U.Rows(),+ys: U.Rows(),+id: Nat) -> Type:
  (&zs:U.Rows() ->
    {M.run(xs,ys,id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),ys}) : S.Value} &
    {M.run(xs,Cold.table(ys),id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),zs}) : S.Value})

def Laws.preserves(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  Answer.retained(xs,ys,E.bound(xs,ys,i),M.run(xs,ys,id),E.reply(U.Plain{S.Exact{}},xs,ys,i),Laws.frame(xs,ys,id),
    E.total(xs,ys,i,H.entered(xs,ys,id,ok)))

def Laws.fresh_published(xs,ys,id,inside,narrow,ok):
  +xs = xs
  +ys = ys
  +id = id
  +narrow = narrow
  +i = S.bits64(id)
  +start = Cold.table(ys)
  +inside = inside
  +in = A.inside(ys,start,i,inside,Cold.size(S.rows(ys),0n,ys))
  Answer.published(~M.run,xs,ys,id,i,E.bound(xs,start,i),E.reply(U.Plain{S.Exact{}},xs,start,i),
    +ts => live => hit => Laws.cached(xs,ts,id,live,narrow,hit),
    in,Laws.frame(xs,start,id),
    E.total(xs,start,i,H.entered(xs,start,id,ok)),Post.posted(xs,start,i,Cold.blank(ys,i),in,narrow),
    Inv.certified(xs,ys,i,inside,narrow))

def certified_hit(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+w: Nat,
                  inside: {X.outside(S.bits64(id),ys) == False{} : Bool},
                  narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
                  hit: {F.hit(ys,S.bits64(id)) == True{} : Bool},
                  exact: {F.cached(ys,S.bits64(id)) == w : Nat}) ->
  {M.run(xs,ys,id) == W.value(xs,W.Width{w,ys}) : S.Value}:
  %exact : {M.run(xs,ys,id) == W.value(xs,W.Width{_,ys}) : S.Value}
  Laws.cached(xs,ys,id,inside,narrow,hit)

def Laws.valid_update(xs,ys,id,w,inside,narrow,prior,cert):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +w = w
  +inside = inside
  +live = Graph.inside(i,ys,inside)
  +out = F.changed(ys,i,w)
  +hit = Read.hit(ys,i,w,live)
  +exact = Read.exact(ys,i,w,live)
  in = A.inside(ys,out,i,inside,Probe.framed(B.Count{},ys,i,w,{==}))
  (hit,exact,Cold.put(ys,i,w),Inv.put(xs,ys,i,w,live,prior,cert),
    certified_hit(xs,out,id,w,in,narrow,hit,exact))

def Laws.valid_exact(xs,ys,id,w,inside,narrow,hit,valid,cert):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +w = w
  +hit = hit
  +exact = Inv.unique(i,F.cached(ys,i),w,E.compute(xs,Cold.table(ys),i),valid(i,hit),cert)
  (exact,certified_hit(xs,ys,id,w,inside,narrow,hit,exact))

def agreement(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,
              warm: {M.run(xs,ys,id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),ys}) : S.Value},
              proof: (&zs:U.Rows() ->
                {E.reply(U.Plain{S.Exact{}},xs,Cold.table(ys),S.bits64(id)) == W.Width{F.cached(ys,S.bits64(id)),zs} : W.Reply})) ->
  Agrees(xs,ys,id):
  (+zs,stored) = proof
  cold : {M.run(xs,Cold.table(ys),id) == W.value(xs,W.Width{F.cached(ys,S.bits64(id)),zs}) : S.Value} =
    %stored : {M.run(xs,Cold.table(ys),id) == W.value(xs,_) : S.Value}
    Laws.frame(xs,Cold.table(ys),id)
  (zs,warm,cold)

def Laws.fresh_valid(xs,ys,id,inside,narrow,hit,valid):
  +xs = xs
  +ys = ys
  +id = id
  +inside = inside
  +narrow = narrow
  +hit = hit
  agreement(xs,ys,id,Laws.cached(xs,ys,id,inside,narrow,hit),
    Inv.fresh(xs,ys,S.bits64(id),inside,narrow,hit,valid))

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

def Laws.cold_array(xs,ys,id,inside,narrow,open):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  %Fresh.fresh(xs,ys,i,open,inside,narrow) :
    {M.run(xs,Fresh.clear(ys,i),id) == W.value(xs,_) : S.Value}
  Laws.frame(xs,Fresh.clear(ys,i),id)

def Laws.fresh_array(xs,ys,id,inside,narrow,open,hit,sound):
  +xs = xs
  +ys = ys
  +id = id
  +inside = inside
  +narrow = narrow
  +i = S.bits64(id)
  cold : {M.run(xs,Fresh.clear(ys,i),id) == W.value(xs,W.Width{F.cached(ys,i),Fresh.refreshed(ys,i)}) : S.Value} =
    %Equal.sym(Nat,F.cached(ys,i),24n,sound) :
      {M.run(xs,Fresh.clear(ys,i),id) == W.value(xs,W.Width{_,Fresh.refreshed(ys,i)}) : S.Value}
    Laws.cold_array(xs,ys,id,inside,narrow,open)
  (Laws.cached(xs,ys,id,inside,narrow,hit),cold)

# A matching tag and a live frame bit do not certify a stale value.
# A write of any other width creates a hit but fails the check. The
# certificate for the correct width remains true after the write.
def stale_frame(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+v: Nat,
                +live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
                +cert: {Inv.check(xs,ys,i,v) == True{} : Bool},
                wrong: {Nat.is_eq(w,v) == False{} : Bool}) ->
  {F.hit(F.changed(ys,i,w),i) == True{} : Bool} &
  {F.cached(F.changed(ys,i,w),i) == w : Nat} &
  {Inv.check(xs,F.changed(ys,i,w),i,w) == False{} : Bool} &
  {Inv.check(xs,F.changed(ys,i,w),i,v) == True{} : Bool}:
  +out = F.changed(ys,i,w)
  +cold = Equal.sym(U.Rows(),Cold.table(out),Cold.table(ys),Cold.put(ys,i,w))
  (Read.hit(ys,i,w,live),Read.exact(ys,i,w,live),
    %cold : {Inv.agrees(i,w,E.compute(xs,_,i)) == False{} : Bool}
    Inv.different(i,w,v,E.compute(xs,Cold.table(ys),i),Inv.check(xs,ys,i,w),{==},cert,wrong),
    %cold : {Inv.agrees(i,v,E.compute(xs,_,i)) == True{} : Bool}
    cert)
