import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

law coro_ident:
  for +xs: List<&2,List<&2,Nat>>
  for +t: Nat
  for +x: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,t,x),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,t,x) == N.result(xs,N.variable(t,x,S.Scalar{1n},t)) : S.Value}
