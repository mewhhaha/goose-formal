import Base
import ./MaskWrite.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target
import ./LAWS.bend as L

def Target.execution(xs,x,ptr,m):
  M.compiled(L.wide(),xs,x,S.Modulo{m})
