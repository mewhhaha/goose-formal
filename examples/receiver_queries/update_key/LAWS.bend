import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S
import ./QueryUpdate.bend as E

# A disabled query skips the first write. The last write is always visible.
law result:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +v: Nat
  for +b: Bool
  for ok: {G.eval(R.entry(),C.inputs(xs,i,j,v,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,i,j,v,b) == S.Good{E.after(xs,i,j,v,b)} : S.Value}
