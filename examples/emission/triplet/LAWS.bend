import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law emit:
  for +xs: List<&2, Nat>
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Model.run(xs, a, b, c) == S.Good{S.Buffer{xs, [a, b, c]}} : S.Value}
