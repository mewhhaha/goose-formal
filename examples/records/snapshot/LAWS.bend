import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The tag is never read or written. The model exposes the other fields
# in declaration order. The flag compares the new and original depths.
def state(+old: Nat, +next: Nat) -> S.Atom:
  S.Field{0n, S.Bit{Nat.is_eq(old, next)}, S.Field{1n, S.Word{next},
    S.Field{3n, S.Word{old}, S.EmptyRecord{}}}}

law snapshot:
  for flag: Bool
  for +depth: Nat
  for previous: Nat
  for +next: Nat
  {Model.run(flag, depth, previous, next) == S.Good{state(depth,next)} : S.Value}
