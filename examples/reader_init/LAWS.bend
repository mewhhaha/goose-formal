import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law starts_at_zero:
  for +xs: List<&2, Nat>
  {Model.run(xs) == S.cursor(xs, 0n) : S.Value}
