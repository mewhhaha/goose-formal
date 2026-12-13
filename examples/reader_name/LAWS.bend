import Base
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Scan.bend as N
import ./Model.bend as Model

# The returned bytes stop at the first NUL, but the next read begins
# after the entire fixed-width field. A short field consumes nothing.
def expected(+data: List<&2, Nat>, +pos: Nat, +width: Nat) -> S.Atom:
  V.consumed(data, pos, width, N.length(data, pos, width), V.fits(S.count(data), pos, width))

law consume:
  for +data: List<&2, Nat>
  for +pos: Nat
  for +width: Nat
  {Model.run(data, pos, width) == S.Good{expected(data, pos, width)} : S.Value}
