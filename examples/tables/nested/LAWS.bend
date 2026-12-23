import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./NestSpec.bend as N

# N.result answers whether a subtree binds x, or None for a fault.
law contains:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +x: Nat
  for +d: Nat
  {M.run(xs,i,x,d) == N.result(S.Exact{},xs,i,x,d) : Maybe<&2,Bool>}
