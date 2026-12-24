import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./HeapSpec.bend as N

# N.result answers whether a subtree reads the local x, or None for a fault.
law mentions:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +x: Nat
  for +d: Nat
  {M.run(xs,i,x,d) == N.result(S.Exact{},xs,i,x,d) : Maybe<&2,Bool>}
