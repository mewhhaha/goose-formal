import Base
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameFresh.bend as A
import ./FrameReadback.bend as H
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./ScheduleOrder.bend as O
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as L
import ./TailRule.bend as U

# Once the miss returns, the stored value is the answer, including
# every bit of a negative or otherwise non-i32 frame. The separate
# outcome proof excludes failure for an admitted computation.
def Posted(+i: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Unit
    case C.Width{+w,+zs}: {F.hit(zs,i) == True{} : Bool} & {F.cached(zs,i) == w : Nat}

def store(+i: Nat,+w: Nat,+zs: U.Rows(),+b: Bool,
          ok: @yes: {b == True{} : Bool} -> Posted(i,C.Width{w,F.changed(zs,i,w)})) ->
  Posted(i,Bool.pick(C.Reply,b,C.Width{w,F.changed(zs,i,w)},C.Failed{})):
  match b:
    case True{}: ok({==})
    case False{}: Unit{}

def written(+i: Nat,r: C.Reply) -> Posted(i,F.write(i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}:
      store(i,w,zs,Nat.is_lt(i,S.rows(zs)),+yes => (H.hit(zs,i,w,yes),H.exact(zs,i,w,yes)))

def posted(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,zero: {M.bits(ys,i) == 0n : Nat},
           +in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  Posted(i,E.reply(U.Plain{S.Exact{}},xs,ys,i)):
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +next = Bool.pick(C.Reply,F.hit(ys,i),C.Width{F.cached(ys,i),ys},E.miss(xs,ys,i))
  %Equal.sym(Bool,X.outside(i,ys),False{},in) :
    Posted(i,Bool.pick(C.Reply,_,C.Width{0n,ys},Bool.pick(C.Reply,valid,next,C.Failed{})))
  %Equal.sym(Bool,valid,True{},O.both(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),L.inside(i,ys,in),fits)) :
    Posted(i,Bool.pick(C.Reply,_,next,C.Failed{}))
  %Equal.sym(Bool,F.hit(ys,i),False{},A.uncached(ys,i,zero)) :
    Posted(i,Bool.pick(C.Reply,_,C.Width{F.cached(ys,i),ys},E.miss(xs,ys,i)))
  written(i,E.compute(xs,ys,i))
