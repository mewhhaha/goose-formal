import Base
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./WidthEffect.bend as Q
import ./RegionCache.bend as C
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionGraphStored.bend as W
import ./RegionImageFrame.bend as I
import ./RegionJoin.bend as A
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U

# A failed image call supplies no new table. Every completed call
# preserves the width charge, even when its internal size walk writes.
def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+i: Nat,+r: X.Reply,
          done: {X.run(S.Exact{},xs,ys,k) == r : X.Reply}) ->
  {G.cached(T.table(ys,r),i) == G.cached(ys,i) : Nat}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: I.cached(xs,ys,k,b,zs,i,done)

def unseen(+op: Q.Query,+i: Nat) -> {Q.spares(op,F.Width{i}) == True{} : Bool}:
  match op:
    case Q.Size{_}: {==}
    case Q.Fixed{_}: {==}
    case Q.Relative{_}: {==}
    case Q.Run{_}: {==}
    case Q.Answer{_,_}: {==}
    case Q.Frame{_,_,_}: {==}

# Bound a later hit by the initial charge or by the certified write
# that replaced it. W.repeat compares schedules for a shared child.
def history(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
            +safe: T.Safe(xs,ys,log),+shape: {J.valid(s,False{}) == True{} : Bool},
            +valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),+out: {X.outside(i,ys) == False{} : Bool}) ->
  L.Le(G.cached(T.apply(xs,ys,log),i),W.score(s,xs,ys,i)):
  match log:
    case T.Start{}:
      +cost = S.region_max(1n,G.cost(s,xs,ys,S.row_at(ys,i)))
      +old = G.cached(ys,i)
      %Equal.sym(Nat,W.score(s,xs,ys,i),S.region_max(old,cost),G.amount(s,1n,xs,ys,i,out)) : L.Le(old,_)
      A.maxLeft(old,cost)
    case T.Image{+prev,+k}:
      +zs = T.apply(xs,ys,prev)
      +r = X.run(S.Exact{},xs,zs,k)
      %Equal.sym(Nat,G.cached(T.table(zs,r),i),G.cached(zs,i),image(xs,zs,k,i,r,{==})) :
        L.Le(_,W.score(s,xs,ys,i))
      history(s,xs,ys,prev,i,safe,shape,valid,out)
    case T.Query{+prev,+op}:
      +zs = T.apply(xs,ys,prev)
      %Equal.sym(Nat,G.cached(Q.apply(op,xs,zs),i),G.cached(zs,i),Q.kept(op,F.Width{i},xs,zs,unseen(op,i))) :
        L.Le(_,W.score(s,xs,ys,i))
      history(s,xs,ys,prev,i,U.right(T.allows(op,xs,ys),T.safe(xs,ys,prev),safe),shape,valid,out)
    case T.Write{+prev,+k,+w,+t}:
      +zs = T.apply(xs,ys,prev)
      +ok = U.left(T.safe(xs,ys,prev),T.limit(t,xs,ys,k,w),safe)
      +limit = U.right(T.safe(xs,ys,prev),T.limit(t,xs,ys,k,w),safe)
      +inside : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(zs),S.rows(ys),T.holds(xs,ys,prev,F.Count{},{==})) :
          {Nat.is_lt(i,_) == True{} : Bool}
        G.inside(xs,ys,i,out,G.named(s,1n,xs,ys,i,out,valid))
      W.write(zs,k,i,w,W.score(s,xs,ys,i),Nat.is_eq(k,i),{==},inside,
        eq => W.repeat(t,s,xs,ys,i,w,%eq : {T.limit(t,xs,ys,_,w) == True{} : Bool} limit,shape,valid),
        history(s,xs,ys,prev,i,ok,shape,valid,out))

def bound(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
          done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
          shape: {J.valid(s,False{}) == True{} : Bool},valid: G.Safe(S.Query{s},1n,xs,ys,D.At{i}),
          out: {X.outside(i,ys) == False{} : Bool},hit: {C.hit(zs,i) == True{} : Bool}) ->
  L.Le(S.region_charge(S.cell(S.row_at(zs,i),27n)),W.score(s,xs,ys,i)):
  %hit : L.Le(Bool.pick(Nat,_,S.region_charge(S.cell(S.row_at(zs,i),27n)),0n),W.score(s,xs,ys,i))
  %done : L.Le(G.cached(_,i),W.score(s,xs,ys,i))
  history(s,xs,ys,log,i,safe,shape,valid,out)
