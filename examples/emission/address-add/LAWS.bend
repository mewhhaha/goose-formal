import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./SignedAddress.bend as A

law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  for +wide: Bool
  {Model.run(xs,x,wide) == S.Good{S.Buffer{xs,A.addition(S.bits64(x),wide)}} : S.Value}
