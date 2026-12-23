import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./IntervalSpec.bend as L

# The row of the set's alternatives that starts with the root, or -1.
law find:
  for +sets: List<&2,List<&2,Nat>>
  for +alts: List<&2,List<&2,Nat>>
  for +set: Nat
  for +root: Nat
  {M.run(sets,alts,set,root) == L.value(L.result(S.Exact{},sets,alts,set,root)) : S.Value}
