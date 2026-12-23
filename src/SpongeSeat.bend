import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as M
import ./Semantics.bend as S
import ./Shift.bend as H
import ./Signed.bend as Z

# The cursor of the block loop after i blocks. It wraps with the word, yet
# it stays a multiple of eight, so no position inside a block wraps.
def seat(+k: Nat, +i: Nat) -> Nat:
  B.shift(3n,B.low(k,i))

def small(j: Nat, +b: Nat, few: Z.Below(j,8n)) -> Z.Below(j,8n+b):
  match j:
    case 0n: Unit{}
    case 1n: Unit{}
    case 2n: Unit{}
    case 3n: Unit{}
    case 4n: Unit{}
    case 5n: Unit{}
    case 6n: Unit{}
    case 7n: Unit{}
    case 8n+i: Empty.absurd(Z.Below(8n+i,8n+b),B.impossible(i,few))

def packed(x: Nat, b: Nat, +j: Nat, fit: Z.Below(x,b), few: Z.Below(j,8n)) -> Z.Below(Nat.add(B.shift(3n,x),j),B.shift(3n,b)):
  match x b:
    case 0n 0n: Empty.absurd(Z.Below(j,0n),B.impossible(0n,fit))
    case 0n 1n+c: small(j,B.shift(3n,c),few)
    case 1n+i 0n: Empty.absurd(Z.Below(Nat.add(8n+B.shift(3n,i),j),0n),B.impossible(1n+i,fit))
    case 1n+i 1n+c: packed(i,c,j,fit,few)

# A position inside the block is an exact sum.
def inside(+k: Nat, +i: Nat, +j: Nat, few: Z.Below(j,8n)) -> {S.sum(3n+k,seat(k,i),j) == Nat.add(seat(k,i),j) : Nat}:
  +at = seat(k,i)
  %Equal.sym(Nat,S.sum(3n+k,at,j),Nat.mod(Nat.add(at,j),Z.weight(3n+k)),D.addition(3n+k,at,j)) : {_ == Nat.add(at,j) : Nat}
  M.exact(Z.mask(3n+k),Nat.add(at,j),packed(B.low(k,i),Z.weight(k),j,B.low_fits(k,i),few))

def reduced(+k: Nat, +i: Nat) -> {seat(k,i) == Nat.mod(B.shift(3n,i),Z.weight(3n+k)) : Nat}:
  %Equal.sym(Nat,Nat.mod(B.shift(3n,i),Z.weight(3n+k)),B.low(3n+k,B.shift(3n,i)),H.low(3n+k,B.shift(3n,i))) : {seat(k,i) == _ : Nat}
  Equal.sym(Nat,B.low(3n+k,B.shift(3n,i)),seat(k,i),B.low_shift(3n,k,i))

# The next block starts eight bytes later, modulo the word.
def next(+k: Nat, +i: Nat) -> {S.sum(3n+k,seat(k,i),8n) == seat(k,1n+i) : Nat}:
  +w = Z.weight(3n+k)
  +m = Z.mask(3n+k)
  +x = B.shift(3n,i)
  %Equal.sym(Nat,seat(k,1n+i),Nat.mod(8n+x,w),reduced(k,1n+i)) : {S.sum(3n+k,seat(k,i),8n) == _ : Nat}
  %Equal.sym(Nat,seat(k,i),Nat.mod(x,w),reduced(k,i)) : {S.sum(3n+k,_,8n) == Nat.mod(8n+x,w) : Nat}
  %Equal.sym(Nat,S.sum(3n+k,Nat.mod(x,w),8n),Nat.mod(Nat.add(Nat.mod(x,w),8n),w),D.addition(3n+k,Nat.mod(x,w),8n)) :
    {_ == Nat.mod(8n+x,w) : Nat}
  %A.swap(x,8n) : {Nat.mod(Nat.add(Nat.mod(x,w),8n),w) == Nat.mod(_,w) : Nat}
  M.right(m,8n,Nat.mod(x,w),x,M.reduce(m,x))

def zero(k: Nat) -> {B.low(k,0n) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+i:
      %Equal.sym(Nat,B.low(i,0n),0n,zero(i)) : {Z.twice(_) == 0n : Nat}
      {==}

def start(+k: Nat) -> {seat(k,0n) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+i:
      %Equal.sym(Nat,B.low(i,0n),0n,zero(i)) : {B.shift(3n,Z.twice(_)) == 0n : Nat}
      {==}
