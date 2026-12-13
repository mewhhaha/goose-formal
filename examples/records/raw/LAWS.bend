import Base
import ./Signed.bend as Z
import ./Model.bend as Model

# A matching negative sentinel must never identify the current raw node.
def matches(+stored: Nat, +node: Nat) -> Bool:
  Bool.and(Bool.not(Z.high(63n, node)), Nat.is_eq(stored, node))

law raw_node:
  for +stored: Nat
  for +node: Nat
  {Model.run(stored, node) == Some{matches(stored, node)} : Maybe<&2, Bool>}
