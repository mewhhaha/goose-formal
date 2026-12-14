import Base
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+data: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(P.unsigned(S.count(data)),data)

law emit:
  for +xs: List<&2,Nat>
  for +data: List<&2,Nat>
  {Model.run(xs,data) == S.Good{S.Buffer{xs,bytes(data)}} : S.Value}
