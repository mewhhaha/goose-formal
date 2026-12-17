import Base
import ./FlagField.bend as F
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  F.read_execution(Nat.cmp(id,S.rows(xs)),B.low(32n,id),F.tag(xs,id),F.flags(xs,id),21n)
