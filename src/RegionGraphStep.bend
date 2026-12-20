import Base
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionGraphOutcome.bend as O
import ./RegionJoin.bend as J
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

def join(mode: Nat,m: Nat,n: Nat) -> Nat:
  S.region_join(Nat.is_eq(mode,2n),m,n)

def combine(+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +acc: Nat,+m: Nat,+n: Nat,+r: C.Reply,+fit: M.Fits(acc,m),+small: O.Small(join(mode,m,n)),
            child: O.Outcome(xs,ys,n,r)) ->
  O.Outcome(xs,ys,join(mode,m,n),R.combine(S.Exact{},mode,acc,r)):
  match r:
    case C.Failed{}: child
    case C.Width{+w,+zs}:
      (log,right,done,safe) = child
      +right : M.Fits(w,n) = right
      +largest = Nat.is_eq(mode,2n)
      +b = R.combine(S.Exact{},mode,acc,C.Width{w,zs})
      +next : C.Reply = C.Width{M.next(largest,acc,w),zs}
      %Equal.sym(C.Reply,b,next,M.step(mode,acc,w,m,n,zs,fit,right,small)) : O.Outcome(xs,ys,join(mode,m,n),_)
      (log,M.combine(largest,acc,w,m,n,fit,right,small),done,safe)

def take(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +i: Nat,+active: Bool,+acc: Nat) -> C.Reply:
  +r = R.run(s,S.Exact{},1n,xs,zs,G.child(S.row_at(xs,i)),0n)
  Bool.pick(C.Reply,active,R.combine(S.Exact{},mode,acc,r),C.Width{acc,zs})

def part(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,active: Bool) -> Nat:
  Bool.pick(Nat,active,G.weight(s,1n,xs,ys,G.child(S.row_at(xs,i))),0n)

def first(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+active: Bool,+acc: Nat,+m: Nat,
          run: O.Queries(s,xs,ys),done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
          ok: {Bool.pick(Bool,active,G.valid(s,1n,xs,ys,G.child(S.row_at(xs,i))),True{}) == True{} : Bool},
          fit: M.Fits(acc,m),+small: O.Small(join(mode,m,part(s,xs,ys,i,active)))) ->
  O.Outcome(xs,ys,join(mode,m,part(s,xs,ys,i,active)),take(s,mode,xs,zs,i,active,acc)):
  match active:
    case False{}:
      (log,M.grow(acc,m,join(mode,m,0n),fit,J.joinLeft(Nat.is_eq(mode,2n),m,0n)),done,safe)
    case True{}:
      +key = D.wide(S.row_at(xs,i),10n)
      +n = part(s,xs,ys,i,True{})
      +r = R.run(s,S.Exact{},1n,xs,zs,D.At{key},0n)
      combine(mode,xs,ys,acc,m,n,r,fit,small,
        run(zs,log,key,done,safe,ok,O.down(n,join(mode,m,n),J.joinRight(Nat.is_eq(mode,2n),m,n),small)))

def onward(+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,i: Nat,r: C.Reply) -> C.Reply:
  R.onward(r,S.row_at(xs,i),+zs => +j => +w => R.run(t,S.Exact{},mode,xs,zs,j,w))

def next(+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+m: Nat,+r: C.Reply,rest: O.Fields(t,xs,ys),
         valid: G.Safe(t,mode,xs,ys,G.rest(S.row_at(xs,i))),
         small: O.Small(O.budget(t,mode,xs,ys,G.rest(S.row_at(xs,i)),m)),prev: O.Outcome(xs,ys,m,r)) ->
  O.Outcome(xs,ys,O.budget(t,mode,xs,ys,G.rest(S.row_at(xs,i)),m),onward(t,mode,xs,i,r)):
  match r:
    case C.Failed{}: prev
    case C.Width{w,zs}:
      (log,fit,done,safe) = prev
      rest(mode,zs,log,G.rest(S.row_at(xs,i)),w,m,done,safe,valid,fit,small)

def cost(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,active: Bool) -> Nat:
  join(mode,part(s,xs,ys,i,active),G.weight(t,mode,xs,ys,G.rest(S.row_at(xs,i))))

def advance(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
            +i: Nat,active: Bool,acc: Nat) -> C.Reply:
  onward(t,mode,xs,i,take(s,mode,xs,zs,i,active,acc))

# Reassociate the budget before the first call. Both its contribution
# and the continuation fit, including repeated calls on the new table.
def step(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+acc: Nat,+m: Nat,+active: Bool,
         child: O.Queries(s,xs,ys),rest: O.Fields(t,xs,ys),done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
         ok: {G.links(s,t,mode,xs,ys,i,active) == True{} : Bool},fit: M.Fits(acc,m),
         small: O.Small(join(mode,m,cost(s,t,mode,xs,ys,i,active)))) ->
  O.Outcome(xs,ys,join(mode,m,cost(s,t,mode,xs,ys,i,active)),advance(s,t,mode,xs,zs,i,active,acc)):
  +row = S.row_at(xs,i)
  +a = Bool.pick(Bool,active,G.valid(s,1n,xs,ys,G.child(row)),True{})
  +b = G.valid(t,mode,xs,ys,G.rest(row))
  +both = U.right(Nat.is_lt(i,S.rows(xs)),Bool.and(a,b),ok)
  +n = part(s,xs,ys,i,active)
  +p = G.weight(t,mode,xs,ys,G.rest(row))
  +k = join(mode,m,n)
  +end = join(mode,k,p)
  +eq = J.joinAssoc(Nat.is_eq(mode,2n),m,n,p)
  +cap : O.Small(end) = %Equal.sym(Nat,end,join(mode,m,join(mode,n,p)),eq) : O.Small(_) small
  %eq : O.Outcome(xs,ys,_,advance(s,t,mode,xs,zs,i,active,acc))
  next(t,mode,xs,ys,i,k,take(s,mode,xs,zs,i,active,acc),rest,U.right(a,b,both),cap,
    first(s,mode,xs,ys,zs,log,i,active,acc,m,child,done,safe,U.left(a,b,both),fit,
      O.down(k,end,J.joinLeft(Nat.is_eq(mode,2n),k,p),cap)))
