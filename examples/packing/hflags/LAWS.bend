import Base
import ./Bits.bend as B
import ./MaskPacking.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def nonnegative(x: Nat) -> Bool:
  Bool.not(Cmp.is_lt(Z.compare(x,0n)))

def valid(raw: Nat, indexes: Nat, mutations: Nat) -> S.Value:
  S.choose(S.bit(nonnegative(raw)),
    S.choose(S.bit(nonnegative(indexes)),S.bit(nonnegative(mutations)),S.bit(False{})),S.bit(False{}))

# Low bit first. For each nonnegative counter the two positions encode
# zero, exactly one, or at least two. The high half of the result is zero.
def result(pool: Bool, slice: Bool, +formats: Nat, +raw: Nat, +indexes: Nat, +mutations: Nat,
           owns: Bool, maps: Bool, +reusable: Bool, val: Bool, +addr: Bool, +prior: Bool) -> S.Atom:
  P.atom(Bool.or(Bool.or(addr,prior),reusable),P.pad([
    pool,slice,B.odd(formats),B.odd(B.half(formats)),
    Nat.is_eq(raw,1n),Nat.is_ge(raw,2n),
    Nat.is_eq(indexes,1n),Nat.is_ge(indexes,2n),
    Nat.is_eq(mutations,1n),Nat.is_ge(mutations,2n),
    maps,owns,val,addr,prior,reusable],16n))

law fields:
  for +pool: Bool
  for +slice: Bool
  for +formats: Nat
  for +raw: Nat
  for +indexes: Nat
  for +mutations: Nat
  for +owns: Bool
  for +maps: Bool
  for +reusable: Bool
  for +val: Bool
  for +addr: Bool
  for +prior: Bool
  for ok: {valid(raw,indexes,mutations) == S.bit(True{}) : S.Value}
  {Model.run(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior) ==
   S.Good{result(pool,slice,formats,raw,indexes,mutations,owns,maps,reusable,val,addr,prior)} : S.Value}
