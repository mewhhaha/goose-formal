import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def suffix(wide: Bool) -> List<&2, Nat>:
  match wide:
    case True{}:
      [80n, 69n]
    case False{}:
      Nil{}

law emit:
  for +xs: List<&2, Nat>
  for +wide: Bool
  {Model.run(xs, wide) == S.Good{S.Buffer{xs, suffix(wide)}} : S.Value}
