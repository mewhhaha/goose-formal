import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The mathematical XOR has one output bit for each pair of input
# bits, including positions where a shorter operand is zero-extended.
def pairs(xs: List<&2,Bool>, ys: List<&2,Bool>) -> List<&2,Bool>:
  match xs ys:
    case a <> more b <> rest:
      Bool.xor(b,a) <> pairs(more,rest)
    case _ _:
      Nil{}

def xor(+n: Nat, a: Nat, b: Nat) -> Nat:
  B.value(pairs(B.digits(n,a),B.digits(n,b)))

law pointwise_bits:
  for +n: Nat
  for +a: Nat
  for +b: Nat
  {B.exclusive_bits(n,a,b) == xor(n,a,b) : Nat}

def pointwise_bits(n,a,b):
  match n:
    case 0n:
      {==}
    case 1n+k:
      +k = k
      +bit = Bool.xor(B.odd(b),B.odd(a))
      +tail = pairs(B.digits(k,B.half(a)),B.digits(k,B.half(b)))
      %Equal.sym(Nat,B.value(bit <> tail),B.push(bit,B.value(tail)),B.prepend(bit,tail)) :
        {B.exclusive_bits(1n+k,a,b) == _ : Nat}
      %pointwise_bits(k,B.half(a),B.half(b)) : {B.exclusive_bits(1n+k,a,b) == B.push(bit,_) : Nat}
      {==}

law pointwise:
  for +n: Nat
  for +a: Nat
  for +b: Nat
  {B.exclusive(n,a,b) == xor(n,a,b) : Nat}

def pointwise(n,a,b):
  match b:
    case 0n:
      pointwise_bits(n,a,0n)
    case 1n+t:
      pointwise_bits(n,a,1n+t)

def no_factor(a: Nat) -> {Nat.mul(a,0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+i:
      no_factor(i)

law product:
  for +n: Nat
  for +a: Nat
  for +b: Nat
  {S.multiply(n,a,b) == Nat.mod(Nat.mul(a,b),Z.weight(n)) : Nat}

def product(n,a,b):
  match a b:
    case 0n _:
      {==}
    case 1n+i 0n:
      %Equal.sym(Nat,Nat.mul(i,0n),0n,no_factor(i)) : {0n == Nat.mod(_,Z.weight(n)) : Nat}
      {==}
    case 1n+i 1n+j:
      {==}

def mix(+n: Nat, prime: Nat, h: Nat, byte: Nat) -> Nat:
  Nat.mod(Nat.mul(xor(n,h,byte),prime),Z.weight(n))

def step(+n: Nat, prime: Nat, h: Nat, byte: Nat) -> Nat:
  S.multiply(n,B.exclusive(n,h,byte),prime)

law exact:
  for +n: Nat
  for +prime: Nat
  for +h: Nat
  for +byte: Nat
  {step(n,prime,h,byte) == mix(n,prime,h,byte) : Nat}

def exact(n,prime,h,byte):
  %pointwise(n,h,byte) : {step(n,prime,h,byte) == Nat.mod(Nat.mul(_,prime),Z.weight(n)) : Nat}
  product(n,B.exclusive(n,h,byte),prime)

# RFC 9923 section 5. Spell the two constants as bytes, independently
# of the seven-bit groups in the source and instruction literals.
def octets(a: Nat, b: Nat, c: Nat, d: Nat) -> List<&2,Bool>:
  B.prefix_bits(8n,a,B.prefix_bits(8n,b,B.prefix_bits(8n,c,B.digits(8n,d))))

def seed_bits() -> List<&2,Bool>:
  B.expand([69n,59n,114n,8n,8n],32n)

def prime_bits() -> List<&2,Bool>:
  B.expand([19n,3n,0n,8n],32n)

def offset() -> {seed_bits() == octets(197n,157n,28n,129n) : List<&2,Bool>}:
  {==}

def factor() -> {prime_bits() == octets(147n,1n,0n,1n) : List<&2,Bool>}:
  {==}

def fold(xs: List<&2,Nat>, +n: Nat, +k: Nat, h: Nat) -> Nat:
  match xs:
    case Nil{}:
      h
    case c <> more:
      fold(more,n,k,mix(n,k,h,c))

law extend:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +n: Nat
  for +k: Nat
  for +h: Nat
  {fold(List.append(&2,Nat,xs,ys),n,k,h) == fold(ys,n,k,fold(xs,n,k,h)) : Nat}

def extend(xs,ys,n,k,h):
  match xs:
    case Nil{}:
      {==}
    case c <> more:
      extend(more,ys,n,k,mix(n,k,h,c))

def bounded(xs: List<&2,Nat>, +n: Nat, +k: Nat, +h: Nat, fits: Z.Below(h,Z.weight(n))) ->
  Z.Below(fold(xs,n,k,h),Z.weight(n)):
  match xs:
    case Nil{}:
      fits
    case +c <> more:
      bounded(more,n,k,mix(n,k,h,c),R.fits(Z.mask(n),Nat.mul(xor(n,h,c),k)))

def seed_bound(xs: List<&2,Nat>, k: Nat, +bits: List<&2,Bool>,
               proof: {B.width(bits) == 32n : Nat}) ->
  Z.Below(fold(xs,32n,k,B.value(bits)),Z.weight(32n)):
  %proof : Z.Below(fold(xs,_,k,B.value(bits)),Z.weight(_))
  bounded(xs,B.width(bits),k,B.value(bits),B.bounded(bits))

law width:
  for xs: List<&2,Nat>
  Z.Below(fold(xs,32n,B.value(prime_bits()),B.value(seed_bits())),Z.weight(32n))

def width(xs):
  seed_bound(xs,B.value(prime_bits()),seed_bits(),{==})

# The runtime consumes a compact seed directly, including for a
# nonempty list shorter or longer than the width of the XOR.
law pattern_xor:
  for +n: Nat
  for +bits: List<&2,Bool>
  for +x: Nat
  {S.pattern_xor(n,bits,x) == B.exclusive_bits(n,B.value(bits),x) : Nat}

def pattern_xor(n,bits,x):
  match n bits:
    case 0n _:
      {==}
    case 1n+i Nil{}:
      {==}
    case 1n+ +i +b <> +tail:
      +x = x
      +lo = B.value(tail)
      +v = B.push(b,lo)
      +lhs = S.pattern_xor(1n+i,b <> tail,x)
      %Equal.sym(Nat,B.value(b <> tail),v,B.prepend(b,tail)) :
        {lhs == B.exclusive_bits(1n+i,_,x) : Nat}
      %Equal.sym(Bool,B.odd(v),b,M.low_bit(b,lo)) :
        {lhs == B.push(Bool.xor(B.odd(x),_),B.exclusive_bits(i,B.half(v),B.half(x))) : Nat}
      %Equal.sym(Nat,B.half(v),lo,M.rest(b,lo)) :
        {lhs == B.push(Bool.xor(B.odd(x),b),B.exclusive_bits(i,_,B.half(x))) : Nat}
      %pattern_xor(i,tail,B.half(x)) : {lhs == B.push(Bool.xor(B.odd(x),b),_) : Nat}
      {==}

law seeded:
  for +n: Nat
  for +bits: List<&2,Bool>
  for +x: Nat
  {S.seeded(n,bits,x) == B.exclusive(n,B.value(bits),x) : Nat}

def seeded(n,bits,x):
  match x:
    case 0n:
      pattern_xor(n,bits,0n)
    case 1n+y:
      pattern_xor(n,bits,1n+y)

# Keep the accumulator as a fixed-width sequence between iterations.
# The multiplication has already reduced the product modulo 2^n, so
# writing the sequence and reading it back loses no information.
def push(+n: Nat, k: List<&2,Bool>, h: List<&2,Bool>, c: Nat) -> List<&2,Bool>:
  B.digits(n,S.by_literal(n,S.seeded(n,h,c),k))

def encoded(xs: List<&2,Nat>, +n: Nat, +k: List<&2,Bool>, h: List<&2,Bool>) -> List<&2,Bool>:
  match xs:
    case Nil{}:
      h
    case c <> more:
      encoded(more,n,k,push(n,k,h,c))

def decoded(+n: Nat, +k: Nat, +h: Nat, +c: Nat) ->
  {B.value(B.digits(n,step(n,k,h,c))) == mix(n,k,h,c) : Nat}:
  %Equal.sym(Nat,step(n,k,h,c),mix(n,k,h,c),exact(n,k,h,c)) :
    {B.value(B.digits(n,_)) == mix(n,k,h,c) : Nat}
  B.recover(n,mix(n,k,h,c),R.fits(Z.mask(n),Nat.mul(xor(n,h,c),k)))

def literal_product(+n: Nat, a: Nat, +bits: List<&2,Bool>) ->
  {S.by_literal(n,a,bits) == S.multiply(n,a,B.value(bits)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+i:
      {==}

def pushed(+n: Nat, +k: List<&2,Bool>, +h: List<&2,Bool>, +c: Nat) ->
  {B.value(push(n,k,h,c)) == mix(n,B.value(k),B.value(h),c) : Nat}:
  +x = B.exclusive(n,B.value(h),c)
  %Equal.sym(Nat,S.seeded(n,h,c),x,seeded(n,h,c)) :
    {B.value(B.digits(n,S.by_literal(n,_,k))) == mix(n,B.value(k),B.value(h),c) : Nat}
  %Equal.sym(Nat,S.by_literal(n,x,k),S.multiply(n,x,B.value(k)),literal_product(n,x,k)) :
    {B.value(B.digits(n,_)) == mix(n,B.value(k),B.value(h),c) : Nat}
  decoded(n,B.value(k),B.value(h),c)

law representation:
  for +xs: List<&2,Nat>
  for +n: Nat
  for +k: List<&2,Bool>
  for +h: List<&2,Bool>
  {B.value(encoded(xs,n,k,h)) == fold(xs,n,B.value(k),B.value(h)) : Nat}

def representation(xs,n,k,h):
  match xs:
    case Nil{}:
      {==}
    case +c <> +more:
      %pushed(n,k,h,c) :
        {B.value(encoded(more,n,k,push(n,k,h,c))) == fold(more,n,B.value(k),_) : Nat}
      representation(more,n,k,push(n,k,h,c))

# The lifetime checker adds a final XOR with a logical right shift.
def finish(+n: Nat, shift: Nat, +x: Nat) -> Nat:
  xor(n,x,B.high(shift,x))

def shifted(+n: Nat, k: List<&2,Bool>, shift: Nat, h: Nat, x: Nat) -> Nat:
  +y = S.by_literal(n,B.exclusive(n,h,x),k)
  B.exclusive(n,y,B.high(shift,y))

law mixed:
  for +n: Nat
  for +k: List<&2,Bool>
  for +shift: Nat
  for +h: Nat
  for +x: Nat
  {shifted(n,k,shift,h,x) == finish(n,shift,mix(n,B.value(k),h,x)) : Nat}

def mixed(n,k,shift,h,x):
  +a = B.exclusive(n,h,x)
  +y = S.by_literal(n,a,k)
  %exact(n,B.value(k),h,x) : {shifted(n,k,shift,h,x) == finish(n,shift,_) : Nat}
  %literal_product(n,a,k) : {shifted(n,k,shift,h,x) == finish(n,shift,_) : Nat}
  pointwise(n,y,B.high(shift,y))

# XOR writes exactly one bit per pair of input digits. Discarding
# its low bit always leaves a representable nonnegative signed word.
def pair_width(n: Nat, a: Nat, b: Nat) ->
  {B.width(pairs(B.digits(n,a),B.digits(n,b))) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %pair_width(k,B.half(a),B.half(b)) :
        {B.width(pairs(B.digits(1n+k,a),B.digits(1n+k,b))) == 1n+_ : Nat}
      {==}

def fits(+n: Nat, +a: Nat, +b: Nat) -> Z.Below(xor(n,a,b),Z.weight(n)):
  %pair_width(n,a,b) : Z.Below(xor(n,a,b),Z.weight(_))
  B.bounded(pairs(B.digits(n,a),B.digits(n,b)))

law reduced:
  for +k: Nat
  for +shift: Nat
  for +x: Nat
  Z.Below(B.half(finish(1n+k,shift,x)),Z.weight(k))

def reduced(k,shift,x):
  +k = k
  +shift = shift
  +x = x
  B.halves(finish(1n+k,shift,x),Z.weight(k),fits(1n+k,x,B.high(shift,x)))
