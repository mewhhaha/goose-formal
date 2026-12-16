import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def row(key: S.Cell, v: Nat) -> List<&2,S.Cell>:
  [S.Scalar{0n},S.Scalar{v},key,S.Scalar{0n},S.Scalar{0n}]

law inserted:
  for +xs: List<&2,List<&2,Nat>>
  for +k: Nat
  for +v: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,k,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,k,v) == N.result(xs,row(N.low(k),v)) : S.Value}
