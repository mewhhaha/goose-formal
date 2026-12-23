import Base
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,ys,i,x,y,record,words,groups,m):
  +i = i
  P.clear_machine(xs,ys,i,P.group(i),x,y,S.EmptyRecord{})
