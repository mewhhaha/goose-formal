import Base
import ./Model.bend as Model

# The lifetime checker compares canonical set identifiers. This
# establishes the predicate on IDs, independently of interning.
law identical_ids:
  for a: Nat
  for b: Nat
  {Model.run(a,b) == Some{Nat.is_eq(a,b)} : Maybe<&2, Bool>}
