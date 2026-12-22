import Base
import ./Bits.bend as B
import ./ClassInvariant.bend as A
import ./Grid.bend as L
import ./LayoutSchedule.bend as J
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./RegionGraph.bend as G
import ./RegionGraphCompare.bend as P
import ./RegionGraphFrame.bend as T
import ./Semantics.bend as S
import ./SignedMath.bend as Y
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

def score(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  G.weight(S.Query{s},1n,xs,ys,D.At{i})

def charge(w: Nat) -> Nat:
  S.region_charge(B.low(32n,w))

def writes(+zs: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}) ->
  {G.cached(C.changed(zs,i,w),i) == charge(w) : Nat}:
  +ts = C.changed(zs,i,w)
  +raw = S.cell(S.row_at(ts,i),27n)
  %Equal.sym(Bool,C.hit(ts,i),True{},E.hit(zs,i,w,inside)) :
    {Bool.pick(Nat,_,S.region_charge(raw),0n) == charge(w) : Nat}
  %E.raw(zs,i,w,inside) : {S.region_charge(raw) == S.region_charge(_) : Nat}
  {==}

# A write can come from a shorter or longer certified path.
def repeat(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+w: Nat,+limit: {T.limit(s,xs,ys,i,w) == True{} : Bool},
           shape: {J.valid(t,False{}) == True{} : Bool},ok: G.Safe(S.Query{t},1n,xs,ys,D.At{i})) ->
  L.Le(charge(w),score(t,xs,ys,i)):
  +a = J.valid(s,False{})
  +b = G.valid(S.Query{s},1n,xs,ys,D.At{i})
  +c = Nat.is_le(charge(w),score(s,xs,ys,i))
  +both = U.right(a,Bool.and(b,c),limit)
  %P.same(S.Query{s},S.Query{t},True{},1n,xs,ys,D.At{i},U.left(a,Bool.and(b,c),limit),shape)(U.left(b,c,both),ok) :
    L.Le(charge(w),_)
  Y.at_most(charge(w),score(s,xs,ys,i),E.second(b,c,both))

def write(+zs: List<&2,List<&2,Nat>>,+k: Nat,+i: Nat,+w: Nat,+n: Nat,+same: Bool,
          test: {Nat.is_eq(k,i) == same : Bool},inside: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
          current: @eq: {k == i : Nat} -> L.Le(charge(w),n),prev: L.Le(G.cached(zs,i),n)) ->
  L.Le(G.cached(C.changed(zs,k,w),i),n):
  match same:
    case True{}:
      +eq = A.index(k,i,test)
      %Equal.sym(Nat,k,i,eq) : L.Le(G.cached(C.changed(zs,_,w),i),n)
      %Equal.sym(Nat,G.cached(C.changed(zs,i,w),i),charge(w),writes(zs,i,w,inside)) : L.Le(_,n)
      current(eq)
    case False{}:
      %Equal.sym(List<&2,Nat>,S.row_at(C.changed(zs,k,w),i),S.row_at(zs,i),E.other(zs,k,i,w,test)) :
        L.Le(S.region_cached(G.memo(),_,i),n)
      prev
