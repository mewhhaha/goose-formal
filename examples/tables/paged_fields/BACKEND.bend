import Base
import ./Paged.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(d,p,k,record,dir,pool,m):
  P.execution(d,p,S.bits64(k),m)
