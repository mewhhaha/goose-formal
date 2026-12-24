import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Mix.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./TypeFind.bend as F
import ./TypeHash.bend as T
import ./TypeSync.bend as Y

# The lookup first brings the index up to date, as type_index_sync does.
# The answer is the head of the bucket that the hash of the five fields
# selects. The record keeps the updated index.
law type_find:
  for +types: List<&2,List<&2,Nat>>
  for +buckets: List<&2,List<&2,Nat>>
  for +links: List<&2,List<&2,Nat>>
  for +count: Nat
  for +kind: Nat
  for +element: Nat
  for +size: Nat
  for +flags: Nat
  for +decl: Nat
  for allowed: {F.allowed(types,buckets,links,count) == S.bit(True{}) : S.Value}
  {M.run(types,buckets,links,count,kind,element,size,flags,decl) ==
    F.found(types,B.half(X.fold([S.bits64(kind),S.bits64(element),S.bits64(size),S.bits64(flags),
        T.last(Nat.is_eq(S.bits64(kind),5n),S.bits64(decl),0n)],64n,B.value(K.prime()),29n,B.value(K.seed()))),
      Y.synced(64n,B.value(K.prime()),B.value(K.seed()),0n,types,buckets,links,count)) : S.Value}
