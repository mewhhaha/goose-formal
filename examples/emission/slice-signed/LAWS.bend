import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./CursorGroups.bend as Q
import ./Model.bend as M
import ./Sleb.bend as E

# Keep all bytes before at and after the canonical groups.
law write:
  for +xs: List<&2,Nat>
  for +at: Nat
  for +x: Nat
  for ok: {S.bit(Nat.is_lt(9n+at,S.count(xs))) == S.bit(True{}) : S.Value}
  {M.run(xs,at,x) == S.Good{Q.result(Q.bytes(True{},x),xs,at)} : S.Value}

law read_back:
  for +xs: List<&2,Nat>
  for +at: Nat
  for +x: Nat
  for ok: {S.bit(Nat.is_lt(9n+at,S.count(xs))) == S.bit(True{}) : S.Value}
  {E.read64(Q.emitted(at,M.run(xs,at,x))) == Some{B.low(64n,x)} : Maybe<&2,Nat>}
