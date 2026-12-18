import Base
import ./LeafStamp.bend as L
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,leaf,a,e,record,data,m):
  +xs = xs
  +i = S.bits64(leaf)
  L.loaded(Nat.cmp(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),L.stamp(S.bits64(a),S.bits64(e)))
