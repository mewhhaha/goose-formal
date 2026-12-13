import Base
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Model.bend as Model

def result(+data: List<&2, Nat>, +pos: Nat, +size: Nat, +ok: Bool) -> S.Atom:
  next = Bool.pick(Nat, ok, Nat.add(pos, size), pos)
  S.Pair{V.answer(data, pos, size, ok), S.Pair{S.View{0n, S.count(data), data}, S.Word{next}}}

def expected(+data: List<&2, Nat>, +pos: Nat, +size: Nat) -> S.Atom:
  result(data, pos, size, V.fits(S.count(data), pos, size))

# Consuming a subview moves the cursor exactly past its last byte.
# Failure returns the empty prefix and preserves the entire record.
law consume:
  for +data: List<&2, Nat>
  for +pos: Nat
  for +size: Nat
  {Model.run(data, pos, size) == S.Good{expected(data, pos, size)} : S.Value}
