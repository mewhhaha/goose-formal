import Base
import ./BINDINGS.bend as Site
import ./Bounds.bend as A
import ./Residue.bend as N
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeSyncResult.bend as R

def Rows() -> Data:
  List<&2,List<&2,Nat>>

def Less(x: Nat, y: Nat) -> Data:
  {Nat.is_lt(x,y) == True{} : Bool}

def bound(+x: Nat, +y: Nat, p: Less(x,y)) -> Z.Below(x,y):
  N.below(x,y,L.truth(Nat.is_lt(x,y),p))

def self(+x: Nat) -> Less(x,1n+x):
  N.smaller(x,1n+x,N.self(x))

def tick(+m: Nat, +i: Nat, p: Less(i,1n+m)) ->
  {N.tick(m,i) == Nat.mod(1n+i,1n+m) : Nat}:
  %Equal.sym(Nat,Nat.mod(1n+i,1n+m),N.tick(m,Nat.mod(i,1n+m)),N.step(m,i)) : {N.tick(m,i) == _ : Nat}
  %Equal.sym(Nat,Nat.mod(i,1n+m),i,N.exact(m,i,bound(i,1n+m,p))) : {N.tick(m,i) == N.tick(m,_) : Nat}
  {==}

def inside(+m: Nat, +i: Nat, p: Less(i,1n+m)) -> Less(N.tick(m,i),1n+m):
  %Equal.sym(Nat,N.tick(m,i),Nat.mod(1n+i,1n+m),tick(m,i,p)) : Less(_,1n+m)
  N.smaller(Nat.mod(1n+i,1n+m),1n+m,N.fits(m,1n+i))

# At most one occurrence of an index in a prefix of one circuit.
# Count down the distance to the next occurrence after a write.
def Left(+m: Nat, i: Nat, d: Nat, j: Nat) -> Data:
  {Nat.mod(Nat.add(i,d),1n+m) == Nat.mod(j,1n+m) : Nat}

def following(+m: Nat, +i: Nat, +d: Nat, p: Less(i,1n+m)) ->
  N.Cong(m,Nat.add(N.tick(m,i),d),Nat.add(1n+i,d)):
  N.right(m,d,N.tick(m,i),1n+i,
    %Equal.sym(Nat,N.tick(m,i),Nat.mod(1n+i,1n+m),tick(m,i,p)) : N.Cong(m,_,1n+i)
    N.reduce(m,1n+i))

def start(+m: Nat, +j: Nat, p: Less(j,1n+m)) -> Left(m,N.tick(m,j),m,j):
  N.join(m,Nat.add(N.tick(m,j),m),Nat.add(1n+j,m),j,following(m,j,m,p),
    %Equal.sym(Nat,Nat.add(1n+j,m),Nat.add(m,1n+j),A.swap(1n+j,m)) : N.Cong(m,_,j)
    N.undo(m,j))

def next(+m: Nat, +i: Nat, +d: Nat, +j: Nat, p: Less(i,1n+m), gap: Left(m,i,1n+d,j)) ->
  Left(m,N.tick(m,i),d,j):
  N.join(m,Nat.add(N.tick(m,i),d),Nat.add(1n+i,d),j,following(m,i,d,p),
    %A.right_succ(i,d) : N.Cong(m,_,j)
    gap)

def apart(+m: Nat, +i: Nat, +d: Nat, +j: Nat, +b: Bool,
          p: Less(1n+d,1n+m), gap: Left(m,i,1n+d,j), test: {Nat.is_eq(j,i) == b : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +same : {j == i : Nat} = Q.identical(j,i,L.truth(Nat.is_eq(j,i),test))
      +eq : {1n+d == 0n : Nat} = N.unique(m,1n+d,0n,bound(1n+d,1n+m,p),Unit{},
        N.cancel(m,i,1n+d,0n,
          %Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)) : N.Cong(m,Nat.add(i,1n+d),_)
          %same : N.Cong(m,Nat.add(i,1n+d),_)
          gap))
      L.conflict({True{} == False{} : Bool},R.nothing(0n,%eq : Less(0n,_) {==}))

def update(+xs: Rows(), +j: Nat, +row: List<&2,Nat>) -> Rows():
  S.replaced(S.replaced(S.replaced(xs,j,0n,S.cell(row,0n)),j,1n,S.cell(row,1n)),j,2n,S.cell(row,2n))

def present(row: List<&2,Nat>) -> Bool:
  Cmp.is_ge(Z.compare32(S.cell(row,Site.marker()),0n))

def bump(b: Bool, +n: Nat) -> Nat:
  Bool.pick(Nat,b,1n+n,n)

def score(n: Nat, +m: Nat, +i: Nat, +xs: Rows()) -> Nat:
  match n:
    case 0n: 0n
    case 1n+t: bump(present(S.row_at(xs,i)),score(t,m,N.tick(m,i),xs))

def other(+xs: Rows(), +j: Nat, +r: List<&2,Nat>, +i: Nat, +diff: {Nat.is_eq(j,i) == False{} : Bool}) ->
  {present(S.row_at(update(xs,j,r),i)) == present(S.row_at(xs,i)) : Bool}:
  +a = S.replaced(xs,j,0n,S.cell(r,0n))
  +b = S.replaced(a,j,1n,S.cell(r,1n))
  %Equal.sym(List<&2,Nat>,S.row_at(update(xs,j,r),i),S.row_at(b,i),T.other_row(b,j,i,2n,S.cell(r,2n),diff)) :
    {present(_) == present(S.row_at(xs,i)) : Bool}
  %Equal.sym(List<&2,Nat>,S.row_at(b,i),S.row_at(a,i),T.other_row(a,j,i,1n,S.cell(r,1n),diff)) :
    {present(_) == present(S.row_at(xs,i)) : Bool}
  %T.other_row(xs,j,i,0n,S.cell(r,0n),diff) : {present(S.row_at(a,i)) == present(_) : Bool}
  {==}

def silent(n: Nat, +m: Nat, +i: Nat, d: Nat, +j: Nat, +xs: Rows(), +r: List<&2,Nat>,
           +inside0: Less(i,1n+m), enough: Less(n,1n+d), +small: Less(d,1n+m), +gap: Left(m,i,d,j)) ->
  {score(n,m,i,update(xs,j,r)) == score(n,m,i,xs) : Nat}:
  match n d:
    case 0n _: {==}
    case 1n+ +k 0n:
      L.conflict({score(1n+k,m,i,update(xs,j,r)) == score(1n+k,m,i,xs) : Nat},R.nothing(k,enough))
    case 1n+ +k 1n+ +e:
      +u = update(xs,j,r)
      +t = N.tick(m,i)
      +diff : {Nat.is_eq(j,i) == False{} : Bool} = apart(m,i,e,j,Nat.is_eq(j,i),small,gap,{==})
      %other(xs,j,r,i,diff) : {score(1n+k,m,i,u) == bump(_,score(k,m,t,xs)) : Nat}
      %silent(k,m,t,e,j,xs,r,inside(m,i,inside0),enough,R.later(e,m,small),next(m,i,e,j,inside0,gap)) :
        {score(1n+k,m,i,u) == bump(present(S.row_at(u,i)),_) : Nat}
      {==}

def monotone(b: Bool, +a: Nat, +c: Nat, p: Less(a,c)) -> Less(bump(b,a),bump(b,c)):
  match b:
    case True{}: p
    case False{}: p

def up(b: Bool, +a: Nat) -> {bump(b,1n+a) == 1n+bump(b,a) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def once(old: Bool, new: Bool, +a: Nat) -> Less(bump(new,a),2n+bump(old,a)):
  match old new:
    case True{} False{}: R.later(a,2n+a,R.later(a,1n+a,self(a)))
    case True{} True{}: R.later(a,1n+a,self(a))
    case False{} True{}: self(a)
    case False{} False{}: R.later(a,1n+a,self(a))

def increased(+n: Nat, +m: Nat, +i: Nat, +j: Nat, +xs: Rows(), +r: List<&2,Nat>, b: Bool,
              +p: Less(i,1n+m), +short: Less(n,1n+m), test: {Nat.is_eq(j,i) == b : Bool},
              tail: Less(score(n,m,N.tick(m,i),update(xs,j,r)),2n+score(n,m,N.tick(m,i),xs))) ->
  Less(score(1n+n,m,i,update(xs,j,r)),2n+score(1n+n,m,i,xs)):
  match b:
    case True{}:
      +a = score(n,m,N.tick(m,i),xs)
      +u = update(xs,j,r)
      +c = score(n,m,N.tick(m,i),u)
      +old = present(S.row_at(xs,i))
      +new = present(S.row_at(u,i))
      +eq : {j == i : Nat} = Q.identical(j,i,L.truth(Nat.is_eq(j,i),test))
      +dist : Left(m,N.tick(m,i),m,j) = %Equal.sym(Nat,j,i,eq) : Left(m,N.tick(m,i),m,_) start(m,i,p)
      %Equal.sym(Nat,c,a,silent(n,m,N.tick(m,i),m,j,xs,r,inside(m,i,p),short,self(m),dist)) :
        Less(bump(new,_),2n+bump(old,a))
      once(old,new,a)
    case False{}:
      +a = score(n,m,N.tick(m,i),xs)
      +u = update(xs,j,r)
      +c = score(n,m,N.tick(m,i),u)
      +old = present(S.row_at(xs,i))
      +new = present(S.row_at(u,i))
      %Equal.sym(Bool,new,old,other(xs,j,r,i,test)) : Less(bump(_,c),2n+bump(old,a))
      %up(old,a) : Less(bump(old,c),1n+_)
      %up(old,1n+a) : Less(bump(old,c),_)
      monotone(old,c,2n+a,tail)

def change(n: Nat, +m: Nat, +i: Nat, +j: Nat, +xs: Rows(), +r: List<&2,Nat>, +p: Less(i,1n+m),
           +short: Less(n,2n+m)) -> Less(score(n,m,i,update(xs,j,r)),2n+score(n,m,i,xs)):
  match n:
    case 0n: {==}
    case 1n+ +k:
      increased(k,m,i,j,xs,r,Nat.is_eq(j,i),p,short,{==},
        change(k,m,N.tick(m,i),j,xs,r,inside(m,i,p),R.later(k,1n+m,short)))
