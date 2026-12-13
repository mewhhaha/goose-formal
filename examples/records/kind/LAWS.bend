import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The parser treats a remaining half of a split token as T_GT (40).
# In all other states it widens the current byte kind without a change.
law current_kind:
  for kind: Nat
  for +half_angle: Bool
  {Model.run(kind, half_angle) == S.word(Bool.pick(Nat, half_angle, 40n, kind)) : S.Value}
