import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law emit:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  {Model.run(xs, ys) == S.Good{S.Buffer{xs, ys}} : S.Value}
