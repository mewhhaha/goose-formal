import Base
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Model.bend as Model

# The child points at the selected bytes of the very same buffer. On
# failure it points at the empty prefix and the parent stays put.
def result(+data: List<&2, Nat>, +at: Nat, +size: Nat, +ok: Bool) -> S.Atom:
  start = Bool.pick(Nat, ok, at, 0n)
  length = Bool.pick(Nat, ok, size, 0n)
  next = Bool.pick(Nat, ok, Nat.add(at, size), at)
  child : S.Atom = S.Pair{S.View{start, length, data}, S.Word{0n}}
  parent : S.Atom = S.Pair{S.View{0n, S.count(data), data}, S.Word{next}}
  S.Pair{S.Pair{child, S.Bit{ok}}, parent}

def expected(+data: List<&2, Nat>, +at: Nat, +size: Nat) -> S.Atom:
  result(data, at, size, V.fits(S.count(data), at, size))

law partition:
  for +data: List<&2, Nat>
  for +at: Nat
  for +size: Nat
  {Model.run(data, at, size) == S.Good{expected(data, at, size)} : S.Value}
