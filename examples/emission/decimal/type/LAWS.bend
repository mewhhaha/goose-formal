import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# A type is named g_t and its number.
law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,103n <> 95n <> 116n <> S.signed_digits(B.low(64n,x))}} : S.Value}
