import Base
import ./Model.bend as Model
import ./Semantics.bend as S

def bytes(wide: Bool) -> List<&2,Nat>:
  match wide:
    case True{}: [6n,7n]
    case False{}: [1n,2n]

law emit:
  for +xs: List<&2,Nat>
  for +wide: Bool
  {Model.run(xs,wide) == S.Good{S.Buffer{xs,bytes(wide)}} : S.Value}
