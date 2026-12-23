import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./WordMachine.bend as M

def Target.execution(xs,pos,ptr,record,m):
  M.execution(xs,S.bits64(pos),m)
