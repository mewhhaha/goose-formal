import Base
import ./LiveCell.bend as V
import ./Semantics.bend as S
import ./Target.bend as Target

# Wrapping arithmetic makes this theorem cover all 64-bit patterns.
def Target.execution(xs,ys,cs,clock,k,i,x,y,live,record,words,groups,cells,m):
  match live:
    case True{}: V.on(xs,ys,cs,clock,S.bits64(k),S.bits64(i),S.bits64(x),S.bits64(y))
    case False{}: V.off(xs,ys,cs,clock,S.bits64(k),S.bits64(i),S.bits64(x),S.bits64(y))
