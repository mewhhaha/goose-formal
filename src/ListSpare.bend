import Base
import ./BINDINGS.bend as Site
import ./Bounds.bend as A
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeSyncResult.bend as R

def negative(row: List<&2,Nat>) -> Bool:
  Cmp.is_lt(Z.compare32(S.cell(row,Site.marker()),0n))

def marker(x: Nat, b: Bool) -> {Cmp.is_lt(Z.order(b,False{},x,0n)) == b : Bool}:
  match x b:
    case 0n True{}: {==}
    case 0n False{}: {==}
    case 1n+n True{}: {==}
    case 1n+n False{}: {==}

def count(dropped: Bool, +n: Nat) -> Nat:
  Bool.pick(Nat,dropped,n,1n+n)

# Count every row whose set is nonnegative, regardless of its key.
# The guard counts vacancies instead. total and reduce connect the two.
def live(xs: W.Rows()) -> Nat:
  match xs:
    case Nil{}: 0n
    case row <> rest: count(negative(row),live(rest))

def balance(+n: Nat, +used: Nat, +empty: Nat, dropped: Bool, count_ok: {Nat.add(empty,used) == n : Nat}) ->
  {Nat.add(Nat.add(Bool.pick(Nat,dropped,1n,0n),empty),count(dropped,used)) == 1n+n : Nat}:
  match dropped:
    case True{}:
      %count_ok : {1n+Nat.add(empty,used) == 1n+_ : Nat}
      {==}
    case False{}:
      %count_ok : {Nat.add(empty,1n+used) == 1n+_ : Nat}
      A.right_succ(empty,used)

def total(xs: W.Rows()) -> {Nat.add(S.negative_rows(xs,Site.marker()),live(xs)) == S.rows(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +row <> +rest:
      +x = S.cell(row,Site.marker())
      %Equal.sym(Bool,negative(row),Z.high(31n,x),marker(x,Z.high(31n,x))) :
        {Nat.add(S.negative_rows(row <> rest,Site.marker()),count(_,live(rest))) == 1n+S.rows(rest) : Nat}
      balance(S.rows(rest),live(rest),S.negative_rows(rest,Site.marker()),Z.high(31n,x),total(rest))

def strip(+n: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(n,a),Nat.add(n,b)) == Nat.is_le(a,b) : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: strip(k,a,b)

def reduce(+old: W.Rows(), +n: Nat) ->
  {Nat.is_le(S.rows(old),Nat.add(S.negative_rows(old,Site.marker()),n)) == Nat.is_le(live(old),n) : Bool}:
  %total(old) : {Nat.is_le(_,Nat.add(S.negative_rows(old,Site.marker()),n)) == Nat.is_le(live(old),n) : Bool}
  strip(S.negative_rows(old,Site.marker()),live(old),n)

def left(xs: W.Rows(), i: Nat) -> Nat:
  match xs i:
    case Nil{} _: 0n
    case +row <> +rest 0n: live(row <> rest)
    case row <> rest 1n+t: left(rest,t)

def end(xs: W.Rows()) -> {left(xs,0n) == live(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case row <> rest: {==}

def after(xs: W.Rows(), i: Nat, p: W.Less(i,S.rows(xs))) ->
  {left(xs,i) == count(negative(S.row_at(xs,i)),left(xs,1n+i)) : Nat}:
  match xs i:
    case Nil{} +t: L.conflict({left([],t) == count(negative(S.row_at([],t)),left([],1n+t)) : Nat},R.nothing(t,p))
    case row <> +rest 0n:
      %end(rest) : {count(negative(row),_) == count(negative(row),left(rest,0n)) : Nat}
      {==}
    case row <> rest 1n+t: after(rest,t,p)

# Unvisited live rows and writes already made must fit in the
# destination. A skipped row leaves both counts alone.
def Room(old: W.Rows(), +h: V.Journal, n: Nat) -> Data:
  W.Less(Nat.add(left(old,V.depth(h)),V.used(h)),1n+n)

def before(+tail: Nat, +seen: Nat, +size: Nat, room: W.Less(Nat.add(1n+tail,seen),1n+size)) ->
  W.Less(seen,size):
  N.smaller(seen,size,A.second_addend(tail,seen,size,W.bound(Nat.add(tail,seen),size,room)))

def open(+old: W.Rows(), +h: V.Journal, +size: Nat, inside: W.Less(V.depth(h),S.rows(old)),
         live_entry: {negative(S.row_at(old,V.depth(h))) == False{} : Bool}, room: Room(old,h,size)) ->
  W.Less(V.used(h),size):
  +i = V.depth(h)
  +tail = left(old,1n+i)
  before(tail,V.used(h),size,
    %live_entry : W.Less(Nat.add(count(_,tail),V.used(h)),1n+size)
    %after(old,i,inside) : W.Less(Nat.add(_,V.used(h)),1n+size)
    room)

def same(+tail: Nat, +seen: Nat, skip: Bool) ->
  {Nat.add(tail,count(skip,seen)) == Nat.add(count(skip,tail),seen) : Nat}:
  match skip:
    case True{}: {==}
    case False{}: A.right_succ(tail,seen)

def keep(+old: W.Rows(), +h: V.Journal, +next: V.Journal, +size: Nat,
         inside: W.Less(V.depth(h),S.rows(old)), depth: {V.depth(next) == 1n+V.depth(h) : Nat},
         cost: {V.used(next) == count(negative(S.row_at(old,V.depth(h))),V.used(h)) : Nat},
         room: Room(old,h,size)) -> Room(old,next,size):
  +i = V.depth(h)
  +tail = left(old,1n+i)
  +skip = negative(S.row_at(old,i))
  +seen = V.used(h)
  %Equal.sym(Nat,V.depth(next),1n+i,depth) : W.Less(Nat.add(left(old,_),V.used(next)),1n+size)
  %Equal.sym(Nat,V.used(next),count(skip,seen),cost) : W.Less(Nat.add(tail,_),1n+size)
  %Equal.sym(Nat,Nat.add(tail,count(skip,seen)),Nat.add(count(skip,tail),seen),same(tail,seen,skip)) :
    W.Less(_,1n+size)
  %after(old,i,inside) : W.Less(Nat.add(_,seen),1n+size)
  room

def start(+old: W.Rows(), +n: Nat, enough: W.Less(live(old),1n+n)) -> Room(old,V.Start{},n):
  %Equal.sym(Nat,Nat.add(left(old,0n),0n),left(old,0n),A.right_zero(left(old,0n))) : W.Less(_,1n+n)
  %Equal.sym(Nat,left(old,0n),live(old),end(old)) : W.Less(_,1n+n)
  enough
