import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

def Target.execution(xs,k,v,record,data0,header0,m):
  +xs = xs
  +k = k
  +v = v
  Equal.sym(S.Value,P.change(xs,S.word(B.low(32n,k)),v),N.result(xs,L.row(N.low(k),v)),P.updated(xs,k,v))
