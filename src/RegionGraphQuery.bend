import Base
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphBound.bend as B
import ./RegionGraphFrame.bend as T
import ./RegionGraphMiss.bend as A
import ./RegionGraphOutcome.bend as O
import ./RegionGraphPreserve.bend as P
import ./RegionGraphStored.bend as W
import ./RegionGraphWrite.bend as V
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./Threshold.bend as H

def select(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+n: Nat,+miss: C.Reply,+test: Bool,
           yes: @hit:{test == True{} : Bool} -> M.Fits(C.cached(zs,i),n),
           done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),no: O.Outcome(xs,ys,n,miss)) ->
  O.Outcome(xs,ys,n,Bool.pick(C.Reply,test,C.Width{C.cached(zs,i),zs},miss)):
  match test:
    case True{}: (log,yes({==}),done,safe)
    case False{}: no

def reply(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Reply:
  R.run(S.Query{s},S.Exact{},1n,xs,zs,D.At{i},0n)

def branches(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Reply:
  Bool.pick(C.Reply,C.hit(zs,i),C.Width{C.cached(zs,i),zs},C.write(S.Exact{},i,A.miss(s,xs,zs,i)))

def guards(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))

def gate(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Reply:
  Bool.pick(C.Reply,guards(zs,i),branches(s,xs,zs,i),C.Failed{})

def enter(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+out: {X.outside(i,ys) == False{} : Bool},
          valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i})) ->
  {reply(s,xs,zs,i) == branches(s,xs,zs,i) : C.Reply}:
  +ok = G.named(s,1n,xs,ys,i,out,valid)
  +no = Equal.trans(Bool,X.outside(i,zs),X.outside(i,ys),False{},P.outside(xs,ys,zs,log,i,done,safe),out)
  +inside = V.inside(xs,ys,zs,log,i,done,safe,G.inside(xs,ys,i,out,ok))
  +test = H.both(Nat.is_lt(i,S.rows(zs)),D.valid_key(S.Exact{},i),inside,G.narrow(xs,ys,i,out,ok))
  %Equal.sym(Bool,X.outside(i,zs),False{},no) :
    {Bool.pick(C.Reply,_,C.Width{0n,zs},gate(s,xs,zs,i)) == branches(s,xs,zs,i) : C.Reply}
  %Equal.sym(Bool,guards(zs,i),True{},test) :
    {Bool.pick(C.Reply,_,branches(s,xs,zs,i),C.Failed{}) == branches(s,xs,zs,i) : C.Reply}
  {==}

def evaluate(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+outside: Bool,
             +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+out: {X.outside(i,ys) == outside : Bool},
             +shape: {J.valid(s,False{}) == True{} : Bool},+valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),
             +small: O.Small(W.score(s,xs,ys,i)),fields: O.Fields(s,xs,ys)) ->
  O.Outcome(xs,ys,W.score(s,xs,ys,i),reply(s,xs,zs,i)):
  match outside:
    case True{}:
      +yes = Equal.trans(Bool,X.outside(i,zs),X.outside(i,ys),True{},P.outside(xs,ys,zs,log,i,done,safe),out)
      %Equal.sym(Bool,X.outside(i,zs),True{},yes) :
        O.Outcome(xs,ys,W.score(s,xs,ys,i),Bool.pick(C.Reply,_,C.Width{0n,zs},gate(s,xs,zs,i)))
      (log,M.zero(W.score(s,xs,ys,i)),done,safe)
    case False{}:
      +n = W.score(s,xs,ys,i)
      +inside = G.inside(xs,ys,i,out,G.named(s,1n,xs,ys,i,out,valid))
      +miss = A.miss(s,xs,zs,i)
      %Equal.sym(C.Reply,reply(s,xs,zs,i),branches(s,xs,zs,i),enter(s,xs,ys,zs,log,i,done,safe,out,valid)) :
        O.Outcome(xs,ys,n,_)
      select(xs,ys,zs,log,i,n,C.write(S.Exact{},i,miss),C.hit(zs,i),
        hit => M.hit(S.cell(S.row_at(zs,i),27n),n,B.bound(s,xs,ys,zs,log,i,done,safe,shape,valid,out,hit),small),
        done,safe,V.write(s,xs,ys,i,miss,shape,inside,valid,small,
          A.total(s,xs,ys,zs,log,i,done,safe,out,valid,small,fields)))

def query(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          shape: {J.valid(s,False{}) == True{} : Bool},fields: O.Fields(s,xs,ys)) ->
  O.Queries(S.Query{s},xs,ys):
  +zs => +log => +i => done => safe => valid => small =>
    evaluate(s,xs,ys,zs,log,i,X.outside(i,ys),done,safe,{==},shape,valid,small,fields)
