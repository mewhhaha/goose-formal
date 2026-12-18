import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S
import ./QueryEffect.bend as E

# A hit leaves the second key untouched. On a miss the second write wins
# even when both arguments designate the same row.
law result:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +b: Bool
  for ok: {G.eval(R.entry(),C.inputs(xs,i,j,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,i,j,b) == S.Good{E.after(xs,i,j,b)} : S.Value}
