import Base
import ./Semantics.bend as S
import ./QueryWrite.bend as D
import ./Target.bend as Target

def Target.execution(xs,i,v,b,record,data,header,m):
  D.bound(xs,i,v,S.Bit{b})
