import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Semantics.bend as S

# The first two words concatenate the unsigned bit patterns of two
# signed fields each. The third places the three flags above component.
def flags(exact: Bool, slotread: Bool, byteview: Bool) -> Nat:
  Nat.add(Bool.pick(Nat,exact,1n,0n),
    Nat.add(Bool.pick(Nat,slotread,2n,0n),Bool.pick(Nat,byteview,4n,0n)))

def last(component: Nat, bits: Nat) -> Nat:
  B.word_or(64n,component,B.low(64n,B.shift(32n,bits)))

# 11400714819323198485 and 14029467366897019727 in little-endian seven-bit groups.
def first_prime() -> List<&2,Bool>:
  B.expand([21n,120n,41n,122n,23n,55n,94n,27n,30n,1n],64n)

def second_prime() -> List<&2,Bool>:
  B.expand([79n,86n,83n,62n,82n,71n,43n,89n,66n,1n],64n)

def raw(first: List<&2,Bool>, second: List<&2,Bool>, h: Nat, x: Nat, y: Nat, z: Nat) -> Nat:
  a0 = S.by_literal(64n,B.exclusive(64n,h,x),first)
  b0 = S.by_literal(64n,B.exclusive(64n,a0,y),second)
  B.exclusive(64n,b0,z)

def step(+p: List<&2,Bool>, +h: Nat, +x: Nat) ->
  {S.by_literal(64n,B.exclusive(64n,h,x),p) == H.mix(64n,B.value(p),h,x) : Nat}:
  Equal.trans(Nat,S.by_literal(64n,B.exclusive(64n,h,x),p),H.step(64n,B.value(p),h,x),
    H.mix(64n,B.value(p),h,x),H.literal_product(64n,B.exclusive(64n,h,x),p),
    H.exact(64n,B.value(p),h,x))

def formula(+first: List<&2,Bool>, +second: List<&2,Bool>, +h: Nat, +x: Nat, +y: Nat, +z: Nat) ->
  {raw(first,second,h,x,y,z) == H.xor(64n,H.mix(64n,B.value(second),H.mix(64n,B.value(first),h,x),y),z) : Nat}:
  +a = S.by_literal(64n,B.exclusive(64n,h,x),first)
  +b = S.by_literal(64n,B.exclusive(64n,a,y),second)
  %step(first,h,x) :
    {raw(first,second,h,x,y,z) == H.xor(64n,H.mix(64n,B.value(second),_,y),z) : Nat}
  %step(second,a,y) : {raw(first,second,h,x,y,z) == H.xor(64n,_,z) : Nat}
  H.pointwise(64n,b,z)

# Settle the three tests before continuing with the two products.
def bits(+a: Bool, +b: Bool, +c: Bool, k: @+v:S.Value -> S.Value) ->
  {S.bind(S.word(0n), +x =>
     S.bind(S.choose(S.bit(a),S.binary(S.BitOr{64n},S.Exact{},x,S.word(1n)),x), +y =>
     S.bind(S.choose(S.bit(b),S.binary(S.BitOr{64n},S.Exact{},y,S.word(2n)),y), +z =>
     S.bind(S.choose(S.bit(c),S.binary(S.BitOr{64n},S.Exact{},z,S.word(4n)),z),k))))
   == k(S.word(flags(a,b,c))) : S.Value}:
  match a b c:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def work(+h: S.Value, +x: Nat, +y: Nat, +v: Nat, +flag: S.Value) -> S.Value:
  S.bind(S.binary(S.BitOr{64n},S.Exact{},S.word(v),S.binary(S.ShiftLeft{64n},S.Exact{},flag,S.word(32n))), +z =>
    S.bind(S.binary(S.Multiply{64n},S.Exact{},S.binary(S.BitXor{64n},S.Exact{},h,S.word(x)),S.Good{S.Flags{first_prime()}}), +w =>
    S.binary(S.BitXor{64n},S.Exact{},S.binary(S.Multiply{64n},S.Exact{},
      S.binary(S.BitXor{64n},S.Exact{},w,S.word(y)),S.Good{S.Flags{second_prime()}}),z)))

def seed() -> List<&2,Bool>:
  B.expand([3n,7n,116n,28n,7n,118n,67n,50n,20n],64n)

def prime() -> List<&2,Bool>:
  B.expand([51n,3n,0n,0n,0n,32n],64n)

def seeded(first: List<&2,Bool>, second: List<&2,Bool>, seed: List<&2,Bool>, x: Nat, y: Nat, z: Nat) -> Nat:
  a0 = S.by_literal(64n,S.seeded(64n,seed,x),first)
  b0 = S.by_literal(64n,B.exclusive(64n,a0,y),second)
  B.exclusive(64n,b0,z)
