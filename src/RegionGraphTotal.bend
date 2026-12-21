import Base
import ./ImageGraph.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as I
import ./LayoutSchedule.bend as J
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionGraphMiss.bend as A
import ./RegionGraphOutcome.bend as O
import ./RegionGraphQuery.bend as Q
import ./RegionGraphRun.bend as V
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

def Good(r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Empty
    case C.Width{_,_}: Unit

def reply(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> C.Reply:
  R.run(I.plan(xs,ys),S.Exact{},1n,xs,ys,D.At{i},0n)

def outside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            yes: {X.outside(i,ys) == True{} : Bool}) ->
  {reply(xs,ys,i) == C.Width{0n,ys} : C.Reply}:
  %Equal.sym(Bool,X.outside(i,ys),True{},yes) :
    {Bool.pick(C.Reply,_,C.Width{0n,ys},Q.gate(I.fields(xs,ys),xs,ys,i)) == C.Width{0n,ys} : C.Reply}
  {==}

def hit(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        ok: G.Safe(I.plan(xs,ys),1n,xs,ys,D.At{i}),out: {X.outside(i,ys) == False{} : Bool},
        yes: {C.hit(ys,i) == True{} : Bool}) ->
  {reply(xs,ys,i) == C.Width{C.cached(ys,i),ys} : C.Reply}:
  +s = I.fields(xs,ys)
  +r : C.Reply = C.Width{C.cached(ys,i),ys}
  %Equal.sym(C.Reply,reply(xs,ys,i),Q.branches(s,xs,ys,i),Q.enter(s,xs,ys,ys,T.Start{},i,{==},{==},out,ok)) :
    {_ == r : C.Reply}
  %Equal.sym(Bool,C.hit(ys,i),True{},yes) :
    {Bool.pick(C.Reply,_,r,C.write(S.Exact{},i,A.miss(s,xs,ys,i))) == r : C.Reply}
  {==}

def direct(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+out: Bool,
           test: {X.outside(i,ys) == out : Bool},ok: G.Safe(I.plan(xs,ys),1n,xs,ys,D.At{i}),
           yes: {C.hit(ys,i) == True{} : Bool}) -> Good(reply(xs,ys,i)):
  match out:
    case True{}:
      %Equal.sym(C.Reply,reply(xs,ys,i),C.Width{0n,ys},outside(xs,ys,i,test)) : Good(_)
      Unit{}
    case False{}:
      %Equal.sym(C.Reply,reply(xs,ys,i),C.Width{C.cached(ys,i),ys},hit(xs,ys,i,ok,test,yes)) : Good(_)
      Unit{}

def forget(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+r: C.Reply,
           result: O.Outcome(xs,ys,n,r)) -> Good(r):
  match r:
    case C.Failed{}: result
    case C.Width{_,_}: Unit{}

def small(+b: Bool,yes: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}: U.impossible({True{} == False{} : Bool},yes)
    case False{}: {==}

def cost(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  G.weight(I.plan(xs,ys),1n,xs,ys,D.At{i})

def ready(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(C.hit(ys,i),Bool.not(Z.high(32n,S.cell(S.row_at(ys,i),27n))))

# A direct hit includes the full signed i32 range. All recursive calls
# beneath a miss instead use the structural magnitude certificate.
def start(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+hit: Bool,
          eq: {ready(ys,i) == hit : Bool},valid: G.Safe(I.plan(xs,ys),1n,xs,ys,D.At{i}),
          ok: {Bool.or(hit,Bool.not(Z.high(31n,cost(xs,ys,i)))) == True{} : Bool}) -> Good(reply(xs,ys,i)):
  match hit:
    case True{}:
      direct(xs,ys,i,X.outside(i,ys),{==},valid,U.left(C.hit(ys,i),Bool.not(Z.high(32n,S.cell(S.row_at(ys,i),27n))),eq))
    case False{}:
      +n = cost(xs,ys,i)
      +shape = J.schedule(1n+S.rows(ys),1n+S.rows(xs))
      forget(xs,ys,n,reply(xs,ys,i),V.run(I.plan(xs,ys),True{},xs,ys,shape)(
        ys,T.Start{},i,{==},{==},valid,small(Z.high(31n,n),ok)))

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ok: {G.allowed(xs,ys,i) == True{} : Bool}) -> Good(reply(xs,ys,i)):
  +a = G.valid(I.plan(xs,ys),1n,xs,ys,D.At{i})
  +b = S.region_budget(H.shape(),13n,4n,G.memo(),xs,ys,i)
  start(xs,ys,i,ready(ys,i),{==},U.left(a,b,ok),U.right(a,b,ok))
