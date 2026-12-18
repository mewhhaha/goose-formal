import Base
import ./Semantics.bend as S
import ./SignedOp.bend as O
import ./Model.bend as M

law emit:
  for +xs: List<&2,Nat>
  for +op: Nat
  for +x: Nat
  {M.run(xs,op,x) == S.Good{S.Buffer{xs,op <> O.bytes(x)}} : S.Value}
