import Base
import ./Bits.bend as B
import ./Octet.bend as Octet
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Target.bend as Target
import ./Model.bend as Model

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  Equal.sym(S.Value,Model.run(xs,x),S.Good{S.Buffer{xs,[B.low(8n,x)]}},L.emit(xs,x))
