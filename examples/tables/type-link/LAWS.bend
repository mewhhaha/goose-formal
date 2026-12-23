import Base
import ./Bits.bend as B
import ./Model.bend as M
import ./OrderedLink.bend as O
import ./Semantics.bend as S

# The new row is linked into its hash bucket at its ordered place. No
# other link and no other bucket changes.
law type_link:
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +id: Nat
  for allowed: {O.allowed(buckets,links,B.low(64n,id)) == S.bit(True{}) : S.Value}
  {M.run(buckets,links,id) == S.Good{O.linked(buckets,links,B.low(64n,id))} : S.Value}
