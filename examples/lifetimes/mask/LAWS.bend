import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# The all-ones sentinel represents every place, even indices 62 and 63.
def member(zero: Bool, all: Bool, ordinary: Bool, present: Bool) -> Bool:
  Bool.pick(Bool,zero,False{},Bool.or(all,Bool.and(ordinary,present)))

def contains(+mask: Nat, +index: Nat) -> Bool:
  member(Nat.is_eq(mask,0n),S.negative_equal(0n,mask),Cmp.is_lt(Z.compare(index,62n)),
    Nat.is_ne(B.masked(64n,S.signed_shift(mask,index),1n),0n))

law membership:
  for +mask: Nat
  for +index: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(mask,index),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(mask,index) == Some{contains(mask,index)} : Maybe<&2,Bool>}
