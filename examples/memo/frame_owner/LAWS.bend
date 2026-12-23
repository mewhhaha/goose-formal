import Base
import ./FrameOwner.bend as M
import ./FrameOwnerSafety.bend as F
import ./Model.bend as Model
import ./Semantics.bend as S

# M.run is the whole rule: follow the tail field of each record type,
# asking the byte-record query about every type on the way. A yes, or
# a missing tail, ends the walk with false. Otherwise the last type
# must be an array that owns growing storage. The tables returned hold
# the memo words that the queries stored.
law follows:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +frozen: Bool
  {Model.run(xs,ys,id,frozen) == M.run(M.Plain{S.Exact{}},xs,ys,S.bits64(id),frozen) : S.Value}

# A type that is no record is refused at once. Neither table changes,
# and no entry condition is needed.
law refuses:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +frozen: Bool
  for plain: {F.record(ys,S.bits64(id)) == False{} : Bool}
  {Model.run(xs,ys,id,frozen) == M.no(xs,ys) : S.Value}
