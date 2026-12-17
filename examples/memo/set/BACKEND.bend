import Base
import ./Bits.bend as B
import ./MemoMachine.bend as H
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,id,k,v,record,data,header,m):
  +xs = xs
  +id = id
  H.compute(xs,id,B.low(32n,id),k,v,Nat.cmp(id,S.rows(xs)),{==})
