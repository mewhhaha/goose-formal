import Base
import ./RegionGraphOutcome.bend as O
import ./LayoutSchedule.bend as J
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionGraphStored.bend as W
import ./RegionMagnitude.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./Threshold.bend as H

def saved(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+w: Nat,+s: S.Schedule,
          shape: {J.valid(s,False{}) == True{} : Bool},safe: T.Safe(xs,ys,log),
          valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),+fit: M.Fits(w,W.score(s,xs,ys,i)),small: O.Small(W.score(s,xs,ys,i))) ->
  T.Safe(xs,ys,T.Write{log,i,w,s}):
  +n = W.score(s,xs,ys,i)
  +a = J.valid(s,False{})
  +b = G.valid(S.Query{s},1n,xs,ys,D.At{i})
  +c = Nat.is_le(W.charge(w),n)
  H.both(T.safe(xs,ys,log),T.limit(s,xs,ys,i,w),safe,H.both(a,Bool.and(b,c),shape,H.both(b,c,valid,
    %Equal.sym(Nat,W.charge(w),S.region_abs(w),M.charge(w,n,fit,small)) : {Nat.is_le(_,n) == True{} : Bool}
    H.le(S.region_abs(w),n,M.magnitude(w,n,fit)))))

def inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+log: T.Trace,
           +i: Nat,done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
           ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) -> {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),T.read(xs,ys,zs,log,F.Count{},done,safe,{==})) : {Nat.is_lt(i,_) == True{} : Bool}
  ok

def commit(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
           +i: Nat,+w: Nat,+log: T.Trace,shape: {J.valid(s,False{}) == True{} : Bool},
           ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),
           +small: O.Small(W.score(s,xs,ys,i)),+fit: M.Fits(w,W.score(s,xs,ys,i)),
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log)) ->
  O.Outcome(xs,ys,W.score(s,xs,ys,i),C.write(S.Exact{},i,C.Width{w,zs})):
  +n = W.score(s,xs,ys,i)
  +out : C.Reply = C.Width{w,C.changed(zs,i,w)}
  +test = Bool.and(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},w))
  +permit = H.both(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},w),
    inside(xs,ys,zs,log,i,done,safe,ok),M.valid(w,n,fit,small))
  %Equal.sym(Bool,test,True{},permit) : O.Outcome(xs,ys,n,Bool.pick(C.Reply,_,out,C.Failed{}))
  (T.Write{log,i,w,s},fit,T.stored(xs,ys,zs,log,i,w,s,done),saved(xs,ys,log,i,w,s,shape,safe,valid,fit,small))

# Commit only on the final receiver returned by the miss.
def write(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: C.Reply,
          shape: {J.valid(s,False{}) == True{} : Bool},ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),+small: O.Small(W.score(s,xs,ys,i)),
          success: O.Outcome(xs,ys,W.score(s,xs,ys,i),r)) ->
  O.Outcome(xs,ys,W.score(s,xs,ys,i),C.write(S.Exact{},i,r)):
  match r:
    case C.Failed{}: match success:
    case C.Width{+w,+zs}:
      (log,fit,done,safe) = success
      commit(s,xs,ys,zs,i,w,log,shape,ok,valid,small,fit,done,safe)
