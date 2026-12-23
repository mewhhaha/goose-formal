import Base
import ./Bits.bend as B
import ./Model.bend as M
import ./Bucket.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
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

# Afterwards the chain of every bucket holds exactly the types whose hash
# selects it, in ascending order. A rebuild makes the chains anew. The other
# updates extend the chains of the types indexed before.
law type_index_chains:
  for +types: List<&2,List<&2,Nat>>
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +count: Nat
  for allowed: {Y.allowed(types,buckets,links,count) == S.bit(True{}) : S.Value}
  for tidy: {Y.tidy(types,buckets,links,count) == True{} : Bool}
  for +after: S.Atom
  for ran: {M.run(types,buckets,links,count) == S.Good{after} : S.Value}
  {Y.orderly(after) == True{} : Bool}

# A rebuild makes at least two buckets for every type, and their number
# stays an u32.
law type_index_capacity:
  for +types: List<&2,List<&2,Nat>>
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +count: Nat
  for allowed: {Y.allowed(types,buckets,links,count) == S.bit(True{}) : S.Value}
  for new: {Nat.is_eq(count,S.rows(types)) == False{} : Bool}
  for few: {Cmp.is_lt(Z.compare(S.rows(buckets),S.rows(types))) == True{} : Bool}
  for +after: S.Atom
  for ran: {M.run(types,buckets,links,count) == S.Good{after} : S.Value}
  {Y.roomy(after) == True{} : Bool}
