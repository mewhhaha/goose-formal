import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# The opcode of f64.const, then the eight bytes of the value, lowest first.
law emit:
  for +xs: List<&2,Nat>
  for +value: Nat
  {Model.run(xs,value) == S.Good{S.Buffer{xs,68n <> S.byte_image(8n,value)}} : S.Value}
