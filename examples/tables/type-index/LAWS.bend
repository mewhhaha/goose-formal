import Base
import ./Bits.bend as B
import ./Model.bend as M
import ./Bucket.bend as K
import ./Semantics.bend as S
import ./TypeSync.bend as Y

# Every type gets its hash and its place in the bucket of that hash. With
# fewer buckets than types the buckets are emptied, doubled and filled again.
# The types stay the same, and nothing changes if all of them are indexed.
law type_index_sync:
  for +types: List<&2,List<&2,Nat>>
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +count: Nat
  for allowed: {Y.allowed(types,buckets,links,count) == S.bit(True{}) : S.Value}
  {M.run(types,buckets,links,count) ==
    S.Good{Y.record(types,Y.synced(64n,B.value(K.prime()),B.value(K.seed()),0n,types,buckets,links,count))} : S.Value}
