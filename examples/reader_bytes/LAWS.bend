import Base
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Model.bend as Model

def result(+data: List<&2, Nat>, +pos: Nat, +size: Nat, +ok: Bool) -> S.Atom:
  V.consumed(data, pos, size, size, ok)

def expected(+data: List<&2, Nat>, +pos: Nat, +size: Nat) -> S.Atom:
  result(data, pos, size, V.fits(S.count(data), pos, size))

# Consuming a subview moves the cursor exactly past its last byte.
# Failure returns the empty prefix and preserves the entire record.
law consume:
  for +data: List<&2, Nat>
  for +pos: Nat
  for +size: Nat
  {Model.run(data, pos, size) == S.Good{expected(data, pos, size)} : S.Value}
