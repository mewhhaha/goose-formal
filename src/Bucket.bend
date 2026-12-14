import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Positive.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# A bitwise mask can discard set bits but cannot introduce any above
# the most significant bit of the mask. No bound on x is needed.
def push_fits(b: Bool, k: Nat, +x: Nat, ok: Z.Below(x,Z.weight(k))) ->
  Z.Below(B.push(b,x),Z.weight(1n+k)):
  match b:
    case True{}:
      B.doubled(x,Z.mask(k),ok)
    case False{}:
      +k = k
      B.lower(Z.twice(x),Z.weight(1n+k),B.doubled(x,Z.mask(k),ok))

law limited:
  for +n: Nat
  for +k: Nat
  for +x: Nat
  for +mask: Nat
  for ok: Z.Below(mask,Z.weight(k))
  Z.Below(B.masked(n,x,mask),Z.weight(k))

def limited(n,k,x,mask,ok):
  match n k mask:
    case 0n _ _:
      Unit{}
    case 1n+i _ 0n:
      Unit{}
    case 1n+i 0n 1n+y:
      Empty.absurd(Z.Below(B.masked(1n+i,x,1n+y),Z.weight(0n)),B.impossible(y,ok))
    case 1n+ +i 1n+ +j 1n+ +y:
      +x = x
      +m : Nat = 1n+y
      push_fits(Bool.and(B.odd(m),B.odd(x)),j,B.masked(i,B.half(x),B.half(m)),
        limited(i,j,B.half(x),B.half(m),B.halves(m,Z.weight(j),ok)))

# The entry check against 2^k - 1 is the ordinary comparison of
# magnitudes, even for word sizes too large to expand in unary.
law maximum:
  for +k: Nat
  for +x: Nat
  {S.threshold(S.Le{},True{},k,x) == S.bit(Nat.is_le(x,Z.mask(k))) : S.Value}

def maximum(k,x):
  +k = k
  +x = x
  %Z.closed(x,Z.mask(k)) : {S.threshold(S.Le{},True{},k,x) == S.bit(_) : S.Value}
  %Z.within(k,x) : {S.threshold(S.Le{},True{},k,x) == S.bit(_) : S.Value}
  {==}

# Same-width checked conversion accepts every value below the sign bit.
def accept(+k: Nat, +x: Nat, ok: Z.Below(x,Z.weight(k))) ->
  {S.checked_signed(S.Exact{},k,S.word(x)) == S.word(x) : S.Value}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,h),Z.sign_threshold(k,x)) :
    {S.within(Bool.not(_),S.word(x)) == S.word(x) : S.Value}
  %Equal.sym(Cmp,Nat.cmp(x,h),LT{},O.less(x,h,ok)) :
    {S.within(Bool.not(Cmp.is_ge(_)),S.word(x)) == S.word(x) : S.Value}
  {==}

# Mathematical bucket operations. Multipliers are bit vectors,
# products are reduced modulo the word size, then bits are selected.
def scale(+n: Nat, k: List<&2,Bool>, x: Nat) -> Nat:
  Nat.mod(Nat.mul(x,B.value(k)),Z.weight(n))

def select(+n: Nat, x: Nat, mask: Nat) -> Nat:
  B.value(B.intersect(B.digits(n,x),B.digits(n,mask)))

def scaled(+n: Nat, +k: List<&2,Bool>, +x: Nat) ->
  {S.by_literal(n,x,k) == scale(n,k,x) : Nat}:
  %H.product(n,x,B.value(k)) : {S.by_literal(n,x,k) == _ : Nat}
  H.literal_product(n,x,k)

def combined(+n: Nat, +x: Nat, +y: Nat, a: Nat, b: Nat, px: {x == a : Nat}, py: {y == b : Nat}) ->
  {B.exclusive(n,x,y) == H.xor(n,a,b) : Nat}:
  %px : {B.exclusive(n,x,y) == H.xor(n,_,b) : Nat}
  %py : {B.exclusive(n,x,y) == H.xor(n,x,_) : Nat}
  H.pointwise(n,x,y)

def spread(+n: Nat, +s: Nat, +x: Nat, a: Nat, px: {x == a : Nat}) ->
  {B.exclusive(n,x,B.high(s,x)) == H.finish(n,s,a) : Nat}:
  %px : {B.exclusive(n,x,B.high(s,x)) == H.finish(n,s,_) : Nat}
  H.pointwise(n,x,B.high(s,x))

def selection(+n: Nat, +x: Nat, +mask: Nat, a: Nat, ok: {x == a : Nat}) ->
  {S.word(B.masked(n,x,mask)) == S.word(select(n,a,mask)) : S.Value}:
  %ok : {S.word(B.masked(n,x,mask)) == S.word(select(n,_,mask)) : S.Value}
  %B.and_digits(n,x,mask) : {S.word(B.masked(n,x,mask)) == S.word(_) : S.Value}
  {==}

def checked(+k: Nat, +x: Nat, +mask: Nat, +a: Nat, ok: {x == a : Nat},
            valid: {S.bit(Bool.not(Z.high(k,mask))) == S.bit(True{}) : S.Value}) ->
  {S.checked_signed(S.Exact{},k,S.word(B.masked(1n+k,x,mask))) ==
   S.word(select(1n+k,a,mask)) : S.Value}:
  %selection(1n+k,x,mask,a,ok) :
    {S.checked_signed(S.Exact{},k,S.word(B.masked(1n+k,x,mask))) == _ : S.Value}
  accept(k,B.masked(1n+k,x,mask),limited(1n+k,k,x,mask,P.below(k,mask,valid)))

# Spell the four 64-bit constants in little-endian bytes. The two
# frontend readers and the Wasm decoder instead produce LEB groups.
def octets(a: Nat, b: Nat, c: Nat, d: Nat, e: Nat, f: Nat, g: Nat, h: Nat) -> List<&2,Bool>:
  B.prefix_bits(8n,a,B.prefix_bits(8n,b,B.prefix_bits(8n,c,B.prefix_bits(8n,d,H.octets(e,f,g,h)))))

def first() -> List<&2,Bool>:
  B.expand([21n,120n,41n,122n,23n,55n,94n,27n,30n,1n],64n)

def first_bytes() -> {first() == octets(21n,124n,74n,127n,185n,121n,55n,158n) : List<&2,Bool>}:
  {==}

def second() -> List<&2,Bool>:
  B.expand([79n,86n,83n,62n,82n,71n,43n,89n,66n,1n],64n)

def second_bytes() -> {second() == octets(79n,235n,212n,39n,61n,174n,178n,194n) : List<&2,Bool>}:
  {==}

def prime() -> List<&2,Bool>:
  B.expand([51n,3n,0n,0n,0n,32n],64n)

def prime_bytes() -> {prime() == octets(179n,1n,0n,0n,0n,1n,0n,0n) : List<&2,Bool>}:
  {==}

def seed() -> List<&2,Bool>:
  B.expand([3n,7n,116n,28n,7n,118n,67n,50n,20n],64n)

def seed_bytes() -> {seed() == octets(131n,3n,157n,115n,176n,15n,101n,20n) : List<&2,Bool>}:
  {==}

def single(+n: Nat, s: Nat, bits: List<&2,Bool>, x: Nat) -> Nat:
  H.finish(n,s,scale(n,bits,x))

def joined(+n: Nat, +left: List<&2,Bool>, +right: List<&2,Bool>, x: Nat, y: Nat) -> Nat:
  H.xor(n,scale(n,left,x),scale(n,right,y))

def pair(+n: Nat, +left: List<&2,Bool>, +right: List<&2,Bool>, s: Nat, x: Nat, y: Nat) -> Nat:
  H.finish(n,s,joined(n,left,right,x,y))

def shift_xor(+n: Nat, s: Nat, +x: Nat) -> Nat:
  B.exclusive(n,x,B.high(s,x))

def initial(+n: Nat, +left: List<&2,Bool>, +right: List<&2,Bool>, x: Nat, y: Nat) -> Nat:
  B.exclusive(n,S.by_literal(n,x,left),S.by_literal(n,y,right))

def joins(+n: Nat, +left: List<&2,Bool>, +right: List<&2,Bool>, +x: Nat, +y: Nat) ->
  {initial(n,left,right,x,y) == joined(n,left,right,x,y) : Nat}:
  combined(n,S.by_literal(n,x,left),S.by_literal(n,y,right),
    scale(n,left,x),scale(n,right,y),scaled(n,left,x),scaled(n,right,y))

def one(+n: Nat, +s: Nat, +bits: List<&2,Bool>, +x: Nat) ->
  {shift_xor(n,s,S.by_literal(n,x,bits)) == single(n,s,bits,x) : Nat}:
  spread(n,s,S.by_literal(n,x,bits),scale(n,bits,x),scaled(n,bits,x))

def two(+n: Nat, +left: List<&2,Bool>, +right: List<&2,Bool>, +s: Nat, +x: Nat, +y: Nat) ->
  {shift_xor(n,s,initial(n,left,right,x,y)) == pair(n,left,right,s,x,y) : Nat}:
  spread(n,s,initial(n,left,right,x,y),joined(n,left,right,x,y),joins(n,left,right,x,y))

def Allowed(k: Nat, mask: Nat) -> Type:
  {S.bit(Bool.not(Z.high(k,mask))) == S.bit(True{}) : S.Value}

def witness(+v: S.Value, +x: Nat, ok: {v == S.word(x) : S.Value}) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (S.Word{x},ok)

def unchecked(+n: Nat, +s: Nat, +bits: List<&2,Bool>, +x: Nat, +mask: Nat) ->
  {S.word(B.masked(n,shift_xor(n,s,S.by_literal(n,x,bits)),mask)) ==
   S.word(select(n,single(n,s,bits,x),mask)) : S.Value}:
  selection(n,shift_xor(n,s,S.by_literal(n,x,bits)),mask,single(n,s,bits,x),one(n,s,bits,x))

def single_checked(+k: Nat, +s: Nat, +bits: List<&2,Bool>, +x: Nat, +mask: Nat, ok: Allowed(k,mask)) ->
  {S.checked_signed(S.Exact{},k,S.word(B.masked(1n+k,shift_xor(1n+k,s,S.by_literal(1n+k,x,bits)),mask))) ==
   S.word(select(1n+k,single(1n+k,s,bits,x),mask)) : S.Value}:
  +n : Nat = 1n+k
  checked(k,shift_xor(n,s,S.by_literal(n,x,bits)),mask,single(n,s,bits,x),one(n,s,bits,x),ok)

def pair_checked(+k: Nat, +left: List<&2,Bool>, +right: List<&2,Bool>, +s: Nat,
                 +x: Nat, +y: Nat, +mask: Nat, ok: Allowed(k,mask)) ->
  {S.checked_signed(S.Exact{},k,
     S.word(B.masked(1n+k,shift_xor(1n+k,s,initial(1n+k,left,right,x,y)),mask))) ==
   S.word(select(1n+k,pair(1n+k,left,right,s,x,y),mask)) : S.Value}:
  +n : Nat = 1n+k
  checked(k,shift_xor(n,s,initial(n,left,right,x,y)),mask,pair(n,left,right,s,x,y),
    two(n,left,right,s,x,y),ok)
