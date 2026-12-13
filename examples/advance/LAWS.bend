import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def allowed(xs: List<&2, Nat>, pos: Nat, ok: Bool, size: Nat) -> Bool:
  Bool.pick(Bool, ok, Nat.is_le(Nat.add(size, pos), S.count(xs)), True{})

def result(+xs: List<&2, Nat>, +pos: Nat, +ok: Bool, size: Nat) -> S.Atom:
  next = Bool.pick(Nat, ok, Nat.add(size, pos), pos)
  S.Pair{S.Bit{ok}, S.Pair{S.View{0n, S.count(xs), xs}, S.Word{next}}}

# A failed read is always allowed and leaves the cursor alone. The exact
# model flags an attempted advance beyond the slice as a fault.
law move:
  for +xs: List<&2, Nat>
  for +pos: Nat
  for +ok: Bool
  for +size: Nat
  {Model.run(xs, pos, ok, size) ==
    S.within(allowed(xs, pos, ok, size), S.Good{result(xs, pos, ok, size)}) : S.Value}
