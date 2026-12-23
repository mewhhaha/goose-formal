import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./TableWalks.bend as A

# Each walk may visit every row of its own table and no more.
law endpoints:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == A.result(xs,ys,i) : S.Value}
