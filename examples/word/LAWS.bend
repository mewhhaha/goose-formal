import Base
import ./Model.bend as Model

def interval(low: Nat, +c: Nat, end: Nat) -> Bool:
  Bool.and(Nat.is_le(low, c), Nat.is_lt(c, end))

# The ASCII word class [A-Za-z0-9_], including digits at any position.
def word(+c: Nat) -> Bool:
  letters = Bool.or(interval(65n, c, 91n), interval(97n, c, 123n))
  Bool.or(letters, Bool.or(interval(48n, c, 58n), Nat.is_eq(c, 95n)))

law word_byte:
  for c: Nat
  {Model.run(c) == Some{word(c)} : Maybe<&2, Bool>}
