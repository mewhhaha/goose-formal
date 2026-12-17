import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./Capture.bend as Tree
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R

# Hits preserve the table. On a miss the chosen branch sets the width
# and returns that same value with the updated receiver.
law cache:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +a: Bool
  for +b: Bool
  for ok: {G.eval(R.entry(),Tree.inputs(xs,id,a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,a,b) == S.Good{C.result(xs,id,a,b)} : S.Value}
