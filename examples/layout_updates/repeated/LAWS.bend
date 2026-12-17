import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./Capture.bend as Tree
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R

# An early padding result leaves the receiver untouched. Otherwise
# the second invocation returns the first value even with both flags off.
law second_hit:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +pad: Bool
  for +a: Bool
  for +b: Bool
  for ok: {G.eval(R.entry(),Tree.inputs(xs,id,pad,a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,pad,a,b) == S.Good{C.expected(xs,id,pad,a,b)} : S.Value}
