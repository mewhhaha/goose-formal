import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# The prefix and the signed decimal text follow the original buffer.
law emit:
  for +xs: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,prefix,x) == S.Good{S.Buffer{xs,S.concat(prefix,S.signed_digits(B.low(64n,x)))}} : S.Value}
