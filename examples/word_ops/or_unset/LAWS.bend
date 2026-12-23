import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model

# The checker leaves the returned -1 at i64. The i32 result is 32 ones.
law unset:
  for +x: Nat
  {Model.run(x) == S.choose(S.bit(Nat.is_eq(x,7n)),S.Good{S.Flags{B.ones(32n)}},S.word(x)) : S.Value}
