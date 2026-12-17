import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R

law copied:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +v: Nat
  for ok: {G.eval(R.entry(),C.inputs(xs,id,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,v) == S.Good{V.pair(0n,S.replaced(xs,id,0n,v),S.cell(S.row_at(xs,id),0n))} : S.Value}
