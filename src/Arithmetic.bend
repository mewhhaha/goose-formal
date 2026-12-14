import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A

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

def reflexive(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      reflexive(i)

def remainder(m: Nat, y: Nat) -> Z.Below(Nat.sub(m,y),1n+m):
  match m y:
    case 0n _:
      Unit{}
    case 1n+i 0n:
      reflexive(i)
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
