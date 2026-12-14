import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+opcode: Nat, +alignment: Nat, +offset: Nat) -> List<&2,Nat>:
  B.low(8n,opcode) <> B.low(7n,alignment) <> P.unsigned(offset)

law emit:
  for +xs: List<&2,Nat>
  for +opcode: Nat
  for +alignment: Nat
  for +offset: Nat
  {Model.run(xs,opcode,alignment,offset) == S.Good{S.Buffer{xs,bytes(opcode,alignment,offset)}} : S.Value}
