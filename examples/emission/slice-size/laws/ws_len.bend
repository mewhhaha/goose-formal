import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def suffix(wide: Bool) -> List<&2, Nat>:
  match wide:
    case True{}:
      [253n, 29n, 1n]
    case False{}:
      [66n, 32n, 136n, 167n]

law emit:
  for +xs: List<&2, Nat>
  for +wide: Bool
  {Model.run(xs, wide) == S.Good{S.Buffer{xs, suffix(wide)}} : S.Value}
