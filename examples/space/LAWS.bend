import Base
import ./Model.bend as Model

# ASCII space or a control character from HT through CR.
def space(+c: Nat) -> Bool:
  Bool.or(Nat.is_eq(c, 32n), Bool.and(Nat.is_le(9n, c), Nat.is_le(c, 13n)))

law whitespace:
  for c: Nat
  {Model.run(c) == Some{space(c)} : Maybe<&2, Bool>}
