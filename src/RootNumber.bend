import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as R
import ./SignedOrder.bend as O
import ./Threshold.bend as T

# A negative two's complement word encodes the symbol index
# (2^64 - 1) - value. The index fits in the nonnegative signed half.
def next(+m: Nat, +x: Nat, fit: Z.Below(x,1n+m)) ->
  {Nat.sub(1n+m,x) == 1n+Nat.sub(m,x) : Nat}:
  match m x:
    case _ 0n: {==}
    case 0n 1n: match fit:
    case 0n 2n+j: match fit:
    case 1n+ +k 1n+ +j: next(k,j,fit)

def large(+h: Nat, +x: Nat, high: Z.Below(h,1n+x)) ->
  Z.Below(Nat.add(h,h),1n+Nat.add(x,h)):
  %A.swap(h,x) : Z.Below(Nat.add(h,h),1n+_)
  %A.right_succ(h,x) : Z.Below(Nat.add(h,h),_)
    A.offset_below(h,h,1n+x,high)

def small(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(1n+k)), high: Z.Below(Z.weight(k),1n+x)) ->
  Z.Below(Nat.sub(Z.mask(1n+k),x),Z.weight(k)):
  +m = Z.mask(1n+k)
  +h = Z.weight(k)
  top : Z.Below(m,Nat.add(h,h)) =
    %Equal.sym(Nat,Nat.add(h,h),Z.weight(1n+k),O.halves(k)) :
      Z.Below(m,_) R.self(m)
  O.remove(x,m,h,T.grow(m,Nat.add(h,h),Nat.add(x,h),top,large(h,x,high)),fit)

def clear(+k: Nat, +i: Nat, +b: Bool,
          eq: {Bool.not(b) == Nat.is_lt(i,Z.weight(k)) : Bool}, fit: Z.Below(i,Z.weight(k))) ->
  {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      Equal.trans(Bool,True{},Nat.is_lt(i,Z.weight(k)),False{},
        Equal.sym(Bool,Nat.is_lt(i,Z.weight(k)),True{},R.smaller(i,Z.weight(k),fit)),
        Equal.sym(Bool,False{},Nat.is_lt(i,Z.weight(k)),eq))

def index(+k: Nat, +id: Nat) -> Nat:
  Nat.sub(Z.mask(1n+k),B.low(1n+k,id))

def low(+k: Nat, +i: Nat, fit: Z.Below(i,Z.weight(1n+k)), high: Z.Below(Z.weight(k),1n+i)) ->
  {Z.high(k,Nat.sub(Z.mask(1n+k),i)) == False{} : Bool}:
  +j = Nat.sub(Z.mask(1n+k),i)
  clear(k,j,Z.high(k,j),Z.within(k,j),small(k,i,fit,high))

def absurd(-Out: Type, x: Nat, bad: Z.Below(x,0n)) -> Out:
  match x:
    case 0n: match bad:
    case 1n+_: match bad:

def negate(+k: Nat, +i: Nat, fit: Z.Below(i,Z.weight(1n+k)), high: Z.Below(Z.weight(k),1n+i)) ->
  {S.difference(1n+k,0n,i) == 1n+Nat.sub(Z.mask(1n+k),i) : Nat}:
  match i:
    case 0n: absurd({S.difference(1n+k,0n,0n) == 1n+Nat.sub(Z.mask(1n+k),0n) : Nat},Z.mask(k),high)
    case 1n+ +j: next(Z.mask(1n+k),1n+j,fit)

def decrement(+i: Nat) -> {S.difference(64n,1n+i,1n) == i : Nat}:
  match i:
    case 0n: {==}
    case 1n+_: {==}

def high(+k: Nat, +i: Nat, test: {Z.high(k,i) == True{} : Bool}) -> Z.Below(Z.weight(k),1n+i):
  %test : O.Half(_,Z.weight(k),i) O.sign(k,i)

def first(+k: Nat, +id: Nat, test: {Z.high(k,B.low(1n+k,id)) == True{} : Bool}) ->
  {S.difference(1n+k,0n,B.low(1n+k,id)) == 1n+index(k,id) : Nat}:
  +i = B.low(1n+k,id)
  negate(k,i,B.low_fits(1n+k,id),high(k,i,test))

def second(+k: Nat, +id: Nat, test: {Z.high(k,B.low(1n+k,id)) == True{} : Bool}) ->
  {Z.high(k,index(k,id)) == False{} : Bool}:
  +i = B.low(1n+k,id)
  low(k,i,B.low_fits(1n+k,id),high(k,i,test))
