import Base
import ./Target.bend as Target
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z

def branch(+zero: Bool, +v: S.Value) ->
  {S.choose(S.bit(Bool.not(zero)),v,S.bit(False{})) ==
   S.choose(S.bit(zero),S.bit(False{}),v) : S.Value}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(mask,index,m):
  +mask = mask
  +index = index
  test = Nat.is_ne(B.masked(64n,S.signed_shift(mask,B.low(6n,index)),1n),0n)
  branch(Nat.is_eq(mask,0n),S.choose(S.bit(S.negative_equal(0n,mask)),S.bit(True{}),
    S.choose(S.bit(Cmp.is_lt(Z.compare(index,62n))),S.bit(test),S.bit(False{}))))
