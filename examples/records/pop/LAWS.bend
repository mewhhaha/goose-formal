import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Model.bend as Model

# Program.instantiation_depth is field 50. Nonpositive signed depths
# stay unchanged. A positive depth loses exactly one frame.
def after(+negative: Bool, +depth: Nat) -> S.Atom:
  S.Field{50n, S.Word{Bool.pick(Nat, negative, depth, Nat.sub(depth, 1n))}, S.EmptyRecord{}}

law pop:
  for +depth: Nat
  {Model.run(depth) == S.Good{after(Z.high(63n, depth), depth)} : S.Value}
