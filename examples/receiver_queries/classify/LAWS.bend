import Base
import ./QueryEffect.bend as E
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as R
import ./Model.bend as M

law update:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +v: Nat
  for ok: {G.eval(R.entry(),C.inputs(xs,i,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,i,v) == S.Good{S.Pair{S.Word{v},E.record(S.replaced(xs,i,0n,v))}} : S.Value}
