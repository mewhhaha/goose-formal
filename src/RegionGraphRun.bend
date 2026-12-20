import Base
import ./LayoutSchedule.bend as J
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionGraphOutcome.bend as O
import ./RegionGraphQuery.bend as Q
import ./RegionGraphStep.bend as A
import ./RegionJoin.bend as L
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

def cost(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,acc: Nat,sign: Bool,active: Bool) -> Nat:
  A.join(mode,acc,Bool.pick(Nat,sign,A.cost(s,t,mode,xs,ys,i,active),0n))

def guarded(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
            +i: Nat,active: Bool,acc: Nat) -> C.Reply:
  Bool.pick(C.Reply,Nat.is_lt(i,S.rows(xs)),A.advance(s,t,mode,xs,zs,i,active,acc),C.Failed{})

def loop(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+acc: Nat,+m: Nat,+sign: Bool,+active: Bool,
         child: O.Queries(s,xs,ys),rest: O.Fields(t,xs,ys),done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
         +ok: {Bool.pick(Bool,sign,G.links(s,t,mode,xs,ys,i,active),True{}) == True{} : Bool},
         fit: M.Fits(acc,m),small: O.Small(cost(s,t,mode,xs,ys,i,m,sign,active))) ->
  O.Outcome(xs,ys,cost(s,t,mode,xs,ys,i,m,sign,active),
    Bool.pick(C.Reply,sign,guarded(s,t,mode,xs,zs,i,active,acc),C.Width{acc,zs})):
  match sign:
    case False{}:
      (log,M.grow(acc,m,A.join(mode,m,0n),fit,L.joinLeft(Nat.is_eq(mode,2n),m,0n)),done,safe)
    case True{}:
      +row = S.row_at(xs,i)
      +a = Bool.pick(Bool,active,G.valid(s,1n,xs,ys,G.child(row)),True{})
      +b = G.valid(t,mode,xs,ys,G.rest(row))
      +inside = U.left(Nat.is_lt(i,S.rows(xs)),Bool.and(a,b),ok)
      +r = A.advance(s,t,mode,xs,zs,i,active,acc)
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
        O.Outcome(xs,ys,cost(s,t,mode,xs,ys,i,m,True{},active),Bool.pick(C.Reply,_,r,C.Failed{}))
      A.step(s,t,mode,xs,ys,zs,log,i,acc,m,active,child,rest,done,safe,ok,fit,small)

def visit(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+at: D.Cursor,+acc: Nat,+m: Nat,
          child: O.Queries(s,xs,ys),rest: O.Fields(t,xs,ys),done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
          ok: G.Safe(S.Visit{s,t},mode,xs,ys,at),fit: M.Fits(acc,m),small: O.Small(O.budget(S.Visit{s,t},mode,xs,ys,at,m))) ->
  O.Outcome(xs,ys,O.budget(S.Visit{s,t},mode,xs,ys,at,m),R.run(S.Visit{s,t},S.Exact{},mode,xs,zs,at,acc)):
  match at:
    case D.Outside{}: J.impossible(ok)
    case D.NoFields{}:
      (log,M.grow(acc,m,A.join(mode,m,0n),fit,L.joinLeft(Nat.is_eq(mode,2n),m,0n)),done,safe)
    case D.At{+i}:
      loop(s,t,mode,xs,ys,zs,log,i,acc,m,D.nonnegative(i),R.active(mode,S.row_at(xs,i)),
        child,rest,done,safe,ok,fit,small)

def Phase(+s: S.Schedule,query: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  match query:
    case True{}: O.Queries(s,xs,ys)
    case False{}: O.Fields(s,xs,ys)

# Induction is on the finite schedule, including every nested query
# and every next-field edge. Neither exhausted case has a valid rank.
def run(+s: S.Schedule,+query: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +shape: {J.valid(s,query) == True{} : Bool}) -> Phase(s,query,xs,ys):
  match s query:
    case S.Query{+fields} True{}:
      Q.query(fields,xs,ys,shape,run(fields,False{},xs,ys,shape))
    case S.Visit{+sub,+rest} False{}:
      +a = J.valid(sub,True{})
      +b = J.valid(rest,False{})
      +mode => +zs => +log => +at => +acc => +m => done => safe => ok => fit => small =>
        visit(sub,rest,mode,xs,ys,zs,log,at,acc,m,
          run(sub,True{},xs,ys,U.left(a,b,shape)),run(rest,False{},xs,ys,U.right(a,b,shape)),
          done,safe,ok,fit,small)
    case S.NoChild{} True{}:
      +zs => +log => +i => done => safe => ok => small => J.impossible(ok)
    case S.Exhausted{} False{}:
      +mode => +zs => +log => +at => +acc => +m => done => safe => ok => fit => small => J.impossible(ok)
    case S.Query{+fields} False{}: U.impossible(O.Fields(S.Query{fields},xs,ys),shape)
    case S.Visit{+sub,+rest} True{}: U.impossible(O.Queries(S.Visit{sub,rest},xs,ys),shape)
    case S.NoChild{} False{}: U.impossible(O.Fields(S.NoChild{},xs,ys),shape)
    case S.Exhausted{} True{}: U.impossible(O.Queries(S.Exhausted{},xs,ys),shape)
