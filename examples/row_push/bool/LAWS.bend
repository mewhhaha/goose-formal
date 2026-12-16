import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

law operation_bool:
  for +xs: List<&2,List<&2,Nat>>
  for +v: Bool
  for +t: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,v,t),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,v,t) == N.result(xs,Bool.pick(List<&2,S.Cell>,v,N.literal(15n,t,1n),N.empty(15n,t))) : S.Value}
