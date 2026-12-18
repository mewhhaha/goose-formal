import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Shift.bend as H
import ./SignedOrder.bend as O
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Mask.bend as M
import ./RowRange.bend as R

# Index of the first set bit in least-significant-first order.
# Reaching the end of the list gives its full length.
def first(bits: List<&2,Bool>) -> Nat:
  match bits:
    case Nil{}: 0n
    case True{} <> _: 0n
    case False{} <> tail: 1n+first(tail)

def step(+b: Bool,+tail: List<&2,Bool>) ->
  {Bool.pick(Nat,b,0n,1n+first(tail)) == first(b <> tail) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def empty(n: Nat) -> {n == first(B.digits(n,0n)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      %empty(k) : {1n+k == 1n+_ : Nat}
      {==}

def scan(+n: Nat, +x: Nat) ->
  {S.trailing(n,x) == first(B.digits(n,x)) : Nat}:
  match n x:
    case 0n _: {==}
    case 1n+k 0n: empty(1n+k)
    case 1n++k 1n++y:
      +b = B.odd(1n+y)
      +r = B.half(1n+y)
      +lhs = S.trailing(1n+k,1n+y)
      %step(b,B.digits(k,r)) : {lhs == _ : Nat}
      %scan(k,r) : {lhs == Bool.pick(Nat,b,0n,1n+_) : Nat}
      {==}

def word(+x: Nat) -> {S.ctz64(S.word(x)) == S.word(first(B.digits(64n,x))) : S.Value}:
  %scan(64n,x) : {S.ctz64(S.word(x)) == S.word(_) : S.Value}
  {==}

def zero() -> {S.ctz64(S.word(0n)) == S.word(64n) : S.Value}:
  {==}

# The shift count is a signed i64 expression. Prove the range check
# before narrowing the count, including when x has the sign bit set.
def count(+x: Nat) -> {False{} == Z.high(6n,B.masked(64n,x,63n)) : Bool}:
  %Equal.sym(Nat,B.masked(64n,x,63n),B.low(6n,x),M.low_mask(6n,58n,x)) :
    {False{} == Z.high(6n,_) : Bool}
  Equal.sym(Bool,Z.high(6n,B.low(6n,x)),False{},R.clear(6n,B.low(6n,x),B.low_fits(6n,x)))

# The decoded zero/tee/-1/xor sequence stores zero and pushes all
# ones. Work at a variable width so no proof expands 2^64 in unary.
def inverse(+n: Nat) -> {B.exclusive_bits(n,0n,Z.mask(n)) == Z.mask(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +lhs = B.exclusive_bits(1n+k,0n,Z.mask(1n+k))
      %inverse(k) : {lhs == B.push(True{},_) : Nat}
      %M.next(Z.mask(k)) : {lhs == B.push(True{},B.exclusive_bits(k,0n,_)) : Nat}
      %M.one(Z.mask(k)) :
        {lhs == B.push(Bool.xor(_,False{}),B.exclusive_bits(k,0n,B.half(Z.mask(1n+k)))) : Nat}
      {==}

def all(+n: Nat) -> {B.exclusive(n,0n,Z.mask(n)) == Z.mask(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: inverse(1n+k)

def suffix(+k: Nat,+n: Nat) ->
  {B.low(n,Z.mask(Nat.add(k,n))) == Z.mask(n) : Nat}:
  %A.swap(n,k) : {B.low(n,Z.mask(_)) == Z.mask(n) : Nat}
  %C.ones(Nat.add(n,k)) : {B.low(n,_) == Z.mask(n) : Nat}
  %C.ones(n) : {B.low(n,C.word(Nat.add(n,k),True{},0n)) == _ : Nat}
  C.lower(n,k,True{},0n)

def shifted(+k: Nat,+n: Nat) ->
  {B.low(Nat.add(k,n),B.shift(k,Z.mask(Nat.add(k,n)))) == B.shift(k,Z.mask(n)) : Nat}:
  %suffix(k,n) :
    {B.low(Nat.add(k,n),B.shift(k,Z.mask(Nat.add(k,n)))) == B.shift(k,_) : Nat}
  H.left(k,n,Z.mask(Nat.add(k,n)))

def high_bits(+width: Nat,+n: Nat,valid: Z.Below(n,width)) ->
  {B.low(width,B.shift(n,Z.mask(width))) == B.shift(n,Z.mask(Nat.sub(width,n))) : Nat}:
  %O.restore(width,n,A.weaken(n,width,valid)) :
    {B.low(_,B.shift(n,Z.mask(_))) == B.shift(n,Z.mask(Nat.sub(width,n))) : Nat}
  shifted(n,Nat.sub(width,n))

def compact(+bits: Nat,+count: Nat) ->
  {B.low(Z.weight(bits),B.shift(B.low(bits,count),Z.mask(Z.weight(bits)))) ==
   B.shift(B.low(bits,count),Z.mask(Nat.sub(Z.weight(bits),B.low(bits,count)))) : Nat}:
  high_bits(Z.weight(bits),B.low(bits,count),B.low_fits(bits,count))
