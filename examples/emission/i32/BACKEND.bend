import Base
import ./Bits.bend as B
import ./MaskWrite.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +lo = B.low(32n,x)
  +p : S.Policy = S.Modulo{m}
  %M.compiled(False{},xs,lo,p) :
    {M.target(False{},xs,lo) == M.returned(_) : S.Value}
  {==}
