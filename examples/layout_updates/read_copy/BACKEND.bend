import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,id,v,record,data,header,m):
  +xs = xs
  +id = id
  V.copied(Nat.cmp(id,S.rows(xs)),False{},xs,id,0n,v,{==})
