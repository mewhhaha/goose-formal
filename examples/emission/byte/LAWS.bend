import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model

# The buffer keeps the entire existing prefix and gains one low byte,
# even when the most significant bit of the i64 input is set.
law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,[B.low(8n,x)]}} : S.Value}
