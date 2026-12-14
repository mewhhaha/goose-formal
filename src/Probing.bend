import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Complement.bend as C
import ./Links.bend as L
import ./ProbeTable.bend as T
import ./Refine.bend as R
import ./Residue.bend as N
import ./Ring.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as H

# This specification has no loop budget and no machine operations.
# A slot stores a one-based reference, or zero for an unused slot.
type Table is Data:
  Index{slots: List<&2,List<&2,Nat>>, rows: List<&2,List<&2,Nat>>, key: Nat}

def accepts(entry: Nat, rows: List<&2,List<&2,Nat>>, key: Nat) -> Bool:
  match entry:
    case 0n:
      True{}
    case 1n+j:
      Nat.is_eq(B.extend(31n,32n,T.get(rows,j)),key)

def stop(t: Table, i: Nat) -> Bool:
  match t:
    case Index{xs,ys,key}:
      accepts(T.get(xs,i),ys,key)

def home(key: Nat, m: Nat) -> Nat:
  K.select(64n,K.single(64n,32n,K.first(),key),m)

# Every skipped position failed the test. The answer is exactly the
# next position and passes the test. N.tick only wraps at the last slot.
def First(d: Nat, +t: Table, +m: Nat, +i: Nat, j: Nat) -> Type:
  match d:
    case 0n:
      Z.Below(i,1n+m) & {stop(t,i) == True{} : Bool} & {i == j : Nat}
    case 1n+u:
      Z.Below(i,1n+m) & {stop(t,i) == False{} : Bool} & First(u,t,m,N.tick(m,i),j)

def copy(d: Nat, +t: Table, +m: Nat, +i: Nat, +j: Nat, proof: First(d,t,m,i,j)) ->
  First(d,t,m,i,j) & First(d,t,m,i,j):
  match d:
    case 0n:
      (p,q,r) = proof
      L.join(Z.Below(i,1n+m),{stop(t,i) == True{} : Bool} & {i == j : Nat},C.twice(i,1n+m,p),
        L.join({stop(t,i) == True{} : Bool},{i == j : Nat},
          R.duplicate(Bool,stop(t,i),True{},q),R.duplicate(Nat,i,j,r)))
    case 1n+ +k:
      (p,q,r) = proof
      L.join(Z.Below(i,1n+m),{stop(t,i) == False{} : Bool} & First(k,t,m,N.tick(m,i),j),C.twice(i,1n+m,p),
        L.join({stop(t,i) == False{} : Bool},First(k,t,m,N.tick(m,i),j),
          R.duplicate(Bool,stop(t,i),False{},q),copy(k,t,m,N.tick(m,i),j,r)))

def Found(limit: Nat, t: Table, +m: Nat, i: Nat) -> Type:
  &d:Nat -> &j:Nat -> Z.Below(d,1n+limit) & Z.Below(j,1n+m) & First(d,t,m,i,j)

def here(+limit: Nat, +t: Table, +m: Nat, +i: Nat, small: Z.Below(i,1n+m),
         ok: {stop(t,i) == True{} : Bool}) -> Found(limit,t,m,i):
  L.twice(Z.Below(i,1n+m),Found(limit,t,m,i),C.twice(i,1n+m,small),p => q =>
    (0n,i,Unit{},p,q,ok,{==}))

def decide(b: Bool, +limit: Nat, +t: Table, +m: Nat, +i: Nat, small: Z.Below(i,1n+m),
           eq: {stop(t,i) == b : Bool}, rest: Found(limit,t,m,N.tick(m,i))) ->
  Found(1n+limit,t,m,i):
  match b:
    case True{}:
      here(1n+limit,t,m,i,small,eq)
    case False{}:
      (d,j,room,bound,path) = rest
      (1n+d,j,room,bound,small,eq,path)

def seek(d: Nat, +t: Table, +m: Nat, +i: Nat, +h: Nat, route: F.Reach(d,m,i,h),
         stop_at_hole: {stop(t,h) == True{} : Bool}) -> Found(d,t,m,i):
  match d:
    case 0n:
      (inside,last) = route
      here(0n,t,m,i,inside,
        %Equal.sym(Nat,i,h,last) : {stop(t,_) == True{} : Bool}
        stop_at_hole)
    case 1n+ +k:
      (inside,rest) = route
      decide(stop(t,i),k,t,m,i,inside,{==},seek(k,t,m,N.tick(m,i),h,rest,stop_at_hole))

def limit(+t: Table, +m: Nat, +i: Nat, +n: Nat, cap: Z.Below(n,1n+m),
          result: Found(n,t,m,i)) -> Found(m,t,m,i):
  (+d,j,bound,small,path) = result
  (d,j,H.grow(d,1n+n,1n+m,bound,cap),small,path)

def reach(+t: Table, +m: Nat, +i: Nat, +h: Nat, route: F.Route(m,i,h),
          empty: {stop(t,h) == True{} : Bool}) -> Found(m,t,m,i):
  (+d,bound,moves) = route
  limit(t,m,i,d,bound,seek(d,t,m,i,h,moves,empty))

def first(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat,
          count: {S.rows(xs) == 1n+m : Nat}, hole: T.Hole(xs)) ->
  Found(m,Index{xs,ys,key},m,K.select(64n,K.single(64n,32n,K.first(),key),m)):
  (+h,inside,free) = hole
  reach(Index{xs,ys,key},m,K.select(64n,K.single(64n,32n,K.first(),key),m),h,
    F.circuit(m,K.select(64n,K.single(64n,32n,K.first(),key),m),h,I.selected(64n,K.single(64n,32n,K.first(),key),m),
      %count : Z.Below(h,_)
      inside),
    %Equal.sym(Nat,T.get(xs,h),0n,free) : {accepts(_,ys,key) == True{} : Bool}
    {==})
