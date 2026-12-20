import Base
import ./Grid.bend as L
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

def Small(n: Nat) -> Data:
  {Z.high(31n,n) == False{} : Bool}

def down(+a: Nat,+b: Nat,le: L.Le(a,b),ok: Small(b)) -> Small(a):
  M.limit(31n,a,b,le,ok)

def Outcome(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,n: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Empty
    case C.Width{w,zs}: &log:T.Trace -> M.Fits(w,n) & T.Done(xs,ys,zs,log) & T.Safe(xs,ys,log)

def grow(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+n: Nat,+r: C.Reply,
         le: L.Le(m,n),ok: Outcome(xs,ys,m,r)) -> Outcome(xs,ys,n,r):
  match r:
    case C.Failed{}: ok
    case C.Width{+w,zs}:
      (log,fit,done,safe) = ok
      (log,M.grow(w,m,n,fit,le),done,safe)

def budget(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,m: Nat) -> Nat:
  S.region_join(Nat.is_eq(mode,2n),m,G.weight(s,mode,xs,ys,at))

# A field loop has an accumulator. Its budget combines the initial
# magnitude with the cost of all remaining children by the same rule
# (sum or maximum) used at each iteration.
def Fields(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+mode:Nat -> @+zs:List<&2,List<&2,Nat>> -> @+log:T.Trace -> @+at:D.Cursor -> @+acc:Nat -> @+m:Nat ->
  @done:T.Done(xs,ys,zs,log) -> @safe:T.Safe(xs,ys,log) -> @valid:G.Safe(s,mode,xs,ys,at) ->
  @fit:M.Fits(acc,m) -> @small:Small(budget(s,mode,xs,ys,at,m)) ->
  Outcome(xs,ys,budget(s,mode,xs,ys,at,m),R.run(s,S.Exact{},mode,xs,zs,at,acc))

def Queries(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+zs:List<&2,List<&2,Nat>> -> @+log:T.Trace -> @+i:Nat ->
  @done:T.Done(xs,ys,zs,log) -> @safe:T.Safe(xs,ys,log) -> @valid:G.Safe(s,1n,xs,ys,D.At{i}) ->
  @small:Small(G.weight(s,1n,xs,ys,D.At{i})) ->
  Outcome(xs,ys,G.weight(s,1n,xs,ys,D.At{i}),R.run(s,S.Exact{},1n,xs,zs,D.At{i},0n))
