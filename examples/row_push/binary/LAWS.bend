import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

law operation_binary:
  for +xs: List<&2,List<&2,Nat>>
  for +op: Nat
  for +l: Nat
  for +r: Nat
  for +t: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,op,l,r,t),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,op,l,r,t) == N.result(xs,N.binary(t,op,l,N.low(r))) : S.Value}
