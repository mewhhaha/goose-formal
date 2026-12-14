import Base
import ./Memarg.bend as A
import ./Model.bend as Model
import ./Semantics.bend as S

def operation(wide: Bool) -> A.Operation:
  match wide:
    case True{}:
      A.Scalar{41n,3n}
    case False{}:
      A.Scalar{40n,2n}

law emit:
  for +xs: List<&2,Nat>
  for +offset: Nat
  for +wide: Bool
  {Model.run(xs,offset,wide) == S.Good{S.Buffer{xs,A.bytes(operation(wide),offset)}} : S.Value}
