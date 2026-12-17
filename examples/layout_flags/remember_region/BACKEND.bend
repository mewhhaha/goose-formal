import Base
import ./FlagField.bend as F
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  F.write_execution(xs,id,20n,Nat.cmp(id,S.rows(xs)),{==})
