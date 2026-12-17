import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,id,v,record,data,header,m):
  V.read_back(0n,xs,id,0n,v)
