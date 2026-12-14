import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+data: List<&2,Nat>, +kind: Nat, +index: Nat) -> List<&2,Nat>:
  S.concat(S.concat(P.unsigned(S.count(data)),data),B.low(8n,kind) <> P.unsigned(index))

law emit:
  for +xs: List<&2,Nat>
  for +data: List<&2,Nat>
  for +kind: Nat
  for +index: Nat
  {Model.run(xs,data,kind,index) == S.Good{S.Buffer{xs,bytes(data,kind,index)}} : S.Value}
