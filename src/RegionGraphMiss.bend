import Base
import ./Grid.bend as L
import ./ImageGraph.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as I
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionGraphOutcome.bend as O
import ./RegionGraphPreserve.bend as P
import ./RegionGraphStored.bend as W
import ./RegionGraphWrite.bend as V
import ./RegionJoin.bend as J
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U

def value(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Nat:
  G.cost(s,xs,ys,S.row_at(ys,i))

def unit(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         out: {X.outside(i,ys) == False{} : Bool}) -> L.Le(1n,W.score(s,xs,ys,i)):
  +n = value(s,xs,ys,i)
  +a = S.region_max(1n,n)
  +c = G.cached(ys,i)
  %Equal.sym(Nat,W.score(s,xs,ys,i),S.region_max(c,a),G.amount(s,1n,xs,ys,i,out)) : L.Le(1n,_)
  L.chain(1n,a,S.region_max(c,a),J.maxLeft(1n,n),J.maxRight(c,a))

def part(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         out: {X.outside(i,ys) == False{} : Bool}) -> L.Le(value(s,xs,ys,i),W.score(s,xs,ys,i)):
  +n = value(s,xs,ys,i)
  +a = S.region_max(1n,n)
  +c = G.cached(ys,i)
  %Equal.sym(Nat,W.score(s,xs,ys,i),S.region_max(c,a),G.amount(s,1n,xs,ys,i,out)) : L.Le(n,_)
  L.chain(n,a,S.region_max(c,a),J.maxRight(1n,n),J.maxRight(c,a))

def array(+test: Bool,+n: Nat,ok: L.Le(1n,n)) -> M.Fits(Bool.pick(Nat,test,0n,1n),n):
  match test:
    case True{}: M.zero(n)
    case False{}: M.one(n,ok)

def pick(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+test: Bool,+a: C.Reply,+b: C.Reply,
         left: O.Outcome(xs,ys,n,a),right: O.Outcome(xs,ys,n,b)) ->
  O.Outcome(xs,ys,n,Bool.pick(C.Reply,test,a,b)):
  match test:
    case True{}: left
    case False{}: right

def children(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Reply:
  +row = S.row_at(zs,i)
  R.run(s,S.Exact{},G.kind(row),xs,zs,R.first(xs,row),0n)

# Read the loop mode and starting cursor on the image callee's receiver.
# Stability is used only to transport the rank and numeric certificate.
def fields(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+out: {X.outside(i,ys) == False{} : Bool},
           ok: {G.fields(s,xs,ys,S.row_at(ys,i)) == True{} : Bool},small: O.Small(W.score(s,xs,ys,i)),
           run: O.Fields(s,xs,ys)) -> O.Outcome(xs,ys,W.score(s,xs,ys,i),children(s,xs,zs,i)):
  +row = S.row_at(ys,i)
  +mode = G.kind(row)
  +j = R.first(xs,row)
  +n = W.score(s,xs,ys,i)
  +c = value(s,xs,ys,i)
  +b = O.budget(s,mode,xs,ys,j,0n)
  +eq = J.zeroLeft(Nat.is_eq(mode,2n),c)
  %Equal.sym(Nat,G.kind(S.row_at(zs,i)),mode,P.kind(xs,ys,zs,log,i,done,safe)) :
    O.Outcome(xs,ys,n,R.run(s,S.Exact{},_,xs,zs,R.first(xs,S.row_at(zs,i)),0n))
  %Equal.sym(D.Cursor,R.first(xs,S.row_at(zs,i)),j,P.first(xs,ys,zs,log,i,done,safe)) :
    O.Outcome(xs,ys,n,R.run(s,S.Exact{},mode,xs,zs,_,0n))
  O.grow(xs,ys,b,n,R.run(s,S.Exact{},mode,xs,zs,j,0n),
    %Equal.sym(Nat,b,c,eq) : L.Le(_,n) part(s,xs,ys,i,out),
    run(mode,zs,log,j,0n,0n,done,safe,ok,M.zero(0n),
      %Equal.sym(Nat,b,c,eq) : O.Small(_) O.down(c,n,part(s,xs,ys,i,out),small)))

def selected(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,i: Nat) -> C.Reply:
  R.choose(xs,zs,i,+m => +ts => +j => R.run(s,S.Exact{},m,xs,ts,j,0n))

def choose(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+out: {X.outside(i,ys) == False{} : Bool},
           +ok: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),small: O.Small(W.score(s,xs,ys,i)),
           run: O.Fields(s,xs,ys)) -> O.Outcome(xs,ys,W.score(s,xs,ys,i),selected(s,xs,zs,i)):
  +row = S.row_at(zs,i)
  +k = S.cell(row,0n)
  +kind = S.cell(row,9n)
  +test = Bool.or(Bool.or(Nat.is_eq(kind,0n),Nat.is_eq(kind,1n)),Nat.is_eq(kind,2n))
  +named = R.container(k,S.cell(row,3n))
  +a : C.Reply = C.Width{R.array(kind),zs}
  +b = children(s,xs,zs,i)
  +c : C.Reply = C.Width{0n,zs}
  +n = W.score(s,xs,ys,i)
  +branch = Bool.pick(C.Reply,named,b,c)
  +r = Bool.pick(C.Reply,Nat.is_eq(k,5n),a,branch)
  +inside = G.inside(xs,ys,i,out,G.named(s,1n,xs,ys,i,out,ok))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},V.inside(xs,ys,zs,log,i,done,safe,inside)) :
    O.Outcome(xs,ys,n,Bool.pick(C.Reply,_,r,C.Failed{}))
  pick(xs,ys,n,Nat.is_eq(k,5n),a,branch,(log,array(test,n,unit(s,xs,ys,i,out)),done,safe),
    pick(xs,ys,n,named,b,c,fields(s,xs,ys,zs,log,i,done,safe,out,G.follow(s,1n,xs,ys,i,out,ok),small,run),
      (log,M.zero(n),done,safe)))

def after(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,i: Nat,r: X.Reply) -> C.Reply:
  R.after(xs,i,r,+m => +ts => +j => R.run(s,S.Exact{},m,xs,ts,j,0n))

def reply(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,+r: X.Reply,
          done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),out: {X.outside(i,ys) == False{} : Bool},
          ok: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),small: O.Small(W.score(s,xs,ys,i)),
          run: O.Fields(s,xs,ys),image: {X.run(S.Exact{},xs,zs,i) == r : X.Reply},passed: I.Success(r)) ->
  O.Outcome(xs,ys,W.score(s,xs,ys,i),after(s,xs,i,r)):
  match r:
    case X.Failed{}: match passed:
    case X.Flagged{True{},+ts}:
      (T.Image{log,i},M.one(W.score(s,xs,ys,i),unit(s,xs,ys,i,out)),T.after(xs,ys,zs,log,i,True{},ts,done,image),safe)
    case X.Flagged{False{},+ts}:
      choose(s,xs,ys,ts,T.Image{log,i},i,T.after(xs,ys,zs,log,i,False{},ts,done,image),safe,out,ok,small,run)

def miss(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Reply:
  after(s,xs,i,X.run(S.Exact{},xs,zs,i))

def total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+out: {X.outside(i,ys) == False{} : Bool},
          +ok: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),small: O.Small(W.score(s,xs,ys,i)),run: O.Fields(s,xs,ys)) ->
  O.Outcome(xs,ys,W.score(s,xs,ys,i),miss(s,xs,zs,i)):
  +valid = G.named(s,1n,xs,ys,i,out,ok)
  +no = Equal.trans(Bool,X.outside(i,zs),X.outside(i,ys),False{},P.outside(xs,ys,zs,log,i,done,safe),out)
  +permit = Equal.trans(Bool,G.call(xs,zs,i),G.call(xs,ys,i),True{},P.call(xs,ys,zs,log,i,done,safe),valid)
  +a = A.allowed(xs,zs,i)
  +b = H.allowed(xs,zs,i)
  reply(s,xs,ys,zs,log,i,X.run(S.Exact{},xs,zs,i),done,safe,out,ok,small,run,{==},
    I.query(xs,zs,i,no,U.left(a,b,permit),U.right(a,b,permit)))
