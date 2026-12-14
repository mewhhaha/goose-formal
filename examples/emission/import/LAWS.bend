import Base
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+module: List<&2,Nat>, +data: List<&2,Nat>, +index: Nat) -> List<&2,Nat>:
  S.concat(S.concat(P.unsigned(S.count(module)),module),
    S.concat(S.concat(P.unsigned(S.count(data)),data),0n <> P.unsigned(index)))

law emit:
  for +xs: List<&2,Nat>
  for +module: List<&2,Nat>
  for +data: List<&2,Nat>
  for +index: Nat
  {Model.run(xs,module,data,index) == S.Good{S.Buffer{xs,bytes(module,data,index)}} : S.Value}
