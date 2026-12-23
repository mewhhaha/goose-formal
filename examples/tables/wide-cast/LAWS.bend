import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./WideCast.bend as W

# The endpoint of the walk over redundant wide casts. A missing row
# or a cycle has no value.
law unwrap:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == W.result(xs,ys,i) : S.Value}
