import Base
import ./IslandCount.bend as I
import ./Semantics.bend as S
import ./Target.bend as Target

# Wrapping arithmetic makes this theorem cover all 64-bit patterns.
def Target.execution(xs,ys,grown,killed,island,root,value,record,roots,frames,m):
  I.compiled(xs,ys,grown,killed,island,S.bits64(root),S.bits64(value),m)
