import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./BottomTree.bend as T

# A path visits every row at most once, so one call for each row and one
# for the end of the path are enough.
law answered:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +node: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,ys,node),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,node) == Some{T.bottom(1n+S.rows(xs),xs,ys,node)} : Maybe<&2,Bool>}
