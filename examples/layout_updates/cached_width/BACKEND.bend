import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./Target.bend as Target

def Target.execution(xs,id,a,b,record,data,header,m):
  +xs = xs
  +id = id
  C.execution(Nat.cmp(id,S.rows(xs)),False{},xs,id,a,b,{==})
