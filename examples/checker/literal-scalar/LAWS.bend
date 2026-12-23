import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./LiteralScalar.bend as T

# A literal parameter, or a node whose type and tree agree: an integer
# type with integer literals, or a floating type with numbers.
law answered:
  for +xs: List<&2,List<&2,Nat>>
  for +ts: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +node: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,ts,ys,node),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ts,ys,node) == Some{T.scalar(65n,xs,ts,ys,S.bits64(node))} : Maybe<&2,Bool>}
