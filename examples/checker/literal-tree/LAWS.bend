import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./LiteralTree.bend as T

# A query that starts at some depth has 65 minus that depth calls left on
# every path. From a depth of 65 on it answers no.
law answered:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +node: Nat
  for +depth: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,ys,node,depth),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,node,depth) == Some{T.literal(Nat.sub(65n,S.bits64(depth)),xs,ys,S.bits64(node))} : Maybe<&2,Bool>}
