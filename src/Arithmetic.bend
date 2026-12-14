import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as R

# The two operands are unsigned patterns. Recover the mathematical
# difference by accounting for exactly one borrow on underflow.
def restore(+m: Nat, +y: Nat, room: Z.Below(y,1n+m)) ->
  {Nat.add(Nat.sub(m,y),y) == m : Nat}:
  match m y:
    case 0n 0n:
      {==}
    case 0n 1n:
      match room:
    case 0n 2n+j:
      match room:
    case 1n+i 0n:
      A.right_zero(1n+i)
    case 1n+i 1n+j:
      +i = i
      +j = j
      %Equal.sym(Nat,Nat.add(Nat.sub(i,j),1n+j),1n+Nat.add(Nat.sub(i,j),j),
        A.right_succ(Nat.sub(i,j),j)) : { _ == 1n+i : Nat}
      %restore(i,j,room) : {1n+Nat.add(Nat.sub(i,j),j) == 1n+_ : Nat}
      {==}

law subtract:
  for +n: Nat
  for +a: Nat
  for +b: Nat
  for bounded: Z.Below(b,Z.weight(n))
  {Nat.add(S.difference(n,a,b),b) == Nat.add(a,B.bias(Nat.is_lt(a,b),n)) : Nat}

def subtract(n,a,b,bounded):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      restore(Z.weight(n),1n+j,A.weaken(1n+j,Z.weight(n),bounded))
    case 1n+i 0n:
      {==}
    case 1n+i 1n+j:
      +i = i
      +j = j
      +d = S.difference(n,i,j)
      %Equal.sym(Nat,Nat.add(d,1n+j),1n+Nat.add(d,j),A.right_succ(d,j)) :
        {_ == 1n+Nat.add(i,B.bias(Nat.is_lt(i,j),n)) : Nat}
      %subtract(n,i,j,B.lower(j,Z.weight(n),bounded)) :
        {1n+Nat.add(d,j) == 1n+_ : Nat}
      {==}

def remainder(m: Nat, y: Nat) -> Z.Below(Nat.sub(m,y),1n+m):
  match m y:
    case 0n _:
      Unit{}
    case 1n+i 0n:
      R.self(i)
    case 1n+i 1n+j:
      +i = i
      +j = j
      A.weaken(Nat.sub(i,j),1n+i,remainder(i,j))

law subtract_fits:
  for +n: Nat
  for +a: Nat
  for b: Nat
  for bounded: Z.Below(a,Z.weight(n))
  Z.Below(S.difference(n,a,b),Z.weight(n))

def subtract_fits(n,a,b,bounded):
  match a b:
    case 0n 0n:
      Unit{}
    case 0n 1n+j:
      remainder(Z.mask(n),j)
    case 1n+i 0n:
      bounded
    case 1n+i 1n+j:
      +i = i
      subtract_fits(n,i,j,B.lower(i,Z.weight(n),bounded))

def extra(+n: Nat, b: Bool) -> R.Cong(Z.mask(n),B.bias(b,n),0n):
  match b:
    case True{}:
      R.period(Z.mask(n))
    case False{}:
      {==}

def borrowed(+n: Nat, +a: Nat, +b: Nat, fit: Z.Below(b,Z.weight(n))) ->
  R.Cong(Z.mask(n),Nat.add(b,S.difference(n,a,b)),a):
  +m = Z.mask(n)
  +d = S.difference(n,a,b)
  +carry = Nat.is_lt(a,b)
  +bias = B.bias(carry,n)
  %A.swap(d,b) : R.Cong(m,_,a)
  %Equal.sym(Nat,Nat.add(d,b),Nat.add(a,bias),subtract(n,a,b,fit)) : R.Cong(m,_,a)
  %A.right_zero(a) : R.Cong(m,Nat.add(a,bias),_)
  R.left(m,a,bias,0n,extra(n,carry))

law addition:
  for +n: Nat
  for +a: Nat
  for +b: Nat
  {S.sum(n,a,b) == Nat.mod(Nat.add(a,b),Z.weight(n)) : Nat}

def addition(n,a,b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+i 0n:
      %A.right_zero(1n+i) : {Nat.mod(_,Z.weight(n)) == Nat.mod(Nat.add(1n+i,0n),Z.weight(n)) : Nat}
      {==}
    case 1n+i 1n+j:
      {==}

def added(+n: Nat, +a: Nat, +b: Nat) ->
  R.Cong(Z.mask(n),Nat.add(a,b),S.sum(n,a,b)):
  +t = Nat.add(a,b)
  +r = Nat.mod(t,Z.weight(n))
  %Equal.sym(Nat,S.sum(n,a,b),r,addition(n,a,b)) : R.Cong(Z.mask(n),t,_)
  R.flip(Z.mask(n),r,t,R.reduce(Z.mask(n),t))

law fits:
  for +op: S.Math
  for +n: Nat
  for +a: Nat
  for +b: Nat
  for fit: Z.Below(a,Z.weight(n))
  Z.Below(S.result(op,n,a,b),Z.weight(n))

def fits(op,n,a,b,fit):
  match op:
    case S.Plus{}:
      %Equal.sym(Nat,S.sum(n,a,b),Nat.mod(Nat.add(a,b),Z.weight(n)),addition(n,a,b)) :
        Z.Below(_,Z.weight(n))
      R.fits(Z.mask(n),Nat.add(a,b))
    case S.Minus{}:
      subtract_fits(n,a,b,fit)
