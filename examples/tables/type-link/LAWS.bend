import Base
import ./Bits.bend as B
import ./Model.bend as M
import ./OrderedLink.bend as O
import ./Semantics.bend as S

# The new row goes in front of the first row of its bucket's chain that
# is not smaller. Only its link, the one before it and the bucket change.
law type_link:
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +id: Nat
  for allowed: {O.allowed(buckets,links,B.low(64n,id)) == S.bit(True{}) : S.Value}
  {M.run(buckets,links,id) == S.Good{O.linked(buckets,links,B.low(64n,id))} : S.Value}
