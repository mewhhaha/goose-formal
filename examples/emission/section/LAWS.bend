import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+kind: Nat, +data: List<&2,Nat>) -> List<&2,Nat>:
  B.low(8n,kind) <> S.concat(P.unsigned(S.count(data)),data)

law emit:
  for +xs: List<&2,Nat>
  for +kind: Nat
  for +data: List<&2,Nat>
  {Model.run(xs,kind,data) == S.Good{S.Buffer{xs,bytes(kind,data)}} : S.Value}
