import Base
import ./Semantics.bend as S
import ./QueryWrite.bend as D
import ./Target.bend as Target

def Target.execution(xs,i,v,record,data,header,m):
  +v = v
  D.bound(xs,i,v,S.Word{v})
