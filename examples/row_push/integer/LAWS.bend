import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

law operation_integer:
  for +xs: List<&2,List<&2,Nat>>
  for +v: Nat
  for +t: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,v,t),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,v,t) == N.result(xs,N.literal(12n,t,v)) : S.Value}
