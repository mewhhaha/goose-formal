import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./Target.bend as Target

def Target.execution(xs,id,pad,a,b,record,data,header,m):
  +xs = xs
  +id = id
  C.repeated_execution(pad,xs,id,a,b)
