import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+opcode: Nat, +argument: Nat) -> List<&2,Nat>:
  B.low(8n,opcode) <> P.unsigned(argument)

law emit:
  for +xs: List<&2,Nat>
  for +opcode: Nat
  for +argument: Nat
  {Model.run(xs,opcode,argument) == S.Good{S.Buffer{xs,bytes(opcode,argument)}} : S.Value}
