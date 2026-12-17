import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MemoRows.bend as M
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

# A matching id leaves every row intact. Otherwise install id and
# invalidate the old flags without clearing adjacent cached values.
law invalidate:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(R.entry(),C.inputs(xs,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id) == S.Good{M.owner(M.clean(xs,id,id))} : S.Value}
