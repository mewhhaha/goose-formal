import Base
import ./Model.bend as Model
import ./Parts.bend as P
import ./Semantics.bend as S

def bytes(+args: List<&2,Nat>, +results: List<&2,Nat>) -> List<&2,Nat>:
  96n <> S.concat(P.unsigned(S.count(args)),S.concat(args,
    S.concat(P.unsigned(S.count(results)),results)))

law emit:
  for +xs: List<&2,Nat>
  for +args: List<&2,Nat>
  for +results: List<&2,Nat>
  {Model.run(xs,args,results) == S.Good{S.Buffer{xs,bytes(args,results)}} : S.Value}
