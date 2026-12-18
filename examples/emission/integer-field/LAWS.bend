import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./SignedAddress.bend as A

law emit:
  for +xs: List<&2,Nat>
  for +w: Nat
  for +x: Nat
  {Model.run(xs,w,x) == S.Good{S.Buffer{xs,A.bytes(x,Nat.is_eq(w,126n))}} : S.Value}
