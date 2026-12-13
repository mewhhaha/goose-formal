import Base
import ./Signed.bend as Z
import ./Model.bend as Model

# On nonempty half-open intervals the intersection is nonempty
# exactly when both strict cross-endpoint inequalities hold. This
# describes the two comparisons even for reversed or empty ranges.
def crosses(a: Nat, b: Nat, c: Nat, d: Nat) -> Bool:
  Bool.and(Cmp.is_lt(Z.compare(a,d)),Cmp.is_lt(Z.compare(c,b)))

law overlap:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  {Model.run(a,b,c,d) == Some{crosses(a,b,c,d)} : Maybe<&2,Bool>}
