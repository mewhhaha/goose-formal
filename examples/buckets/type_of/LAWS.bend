import Base
import ./Bits.bend as B
import ./Mix.bend as M
import ./Bucket.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeHash.bend as T

def hash(+row: List<&2,Nat>, n: Nat, prime: Nat, seed: Nat, z: Nat) -> Nat:
  +kind = S.cell(row,0n)
  last = T.last(Nat.is_eq(kind,5n),S.cell(row,3n),z)
  B.half(M.fold([kind,S.cell(row,1n),S.cell(row,2n),S.cell(row,5n),last],n,prime,29n,seed))

law lookup:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == S.within(Nat.is_lt(id,S.rows(xs)),
    S.word(hash(S.row_at(xs,id),64n,B.value(K.prime()),B.value(K.seed()),0n))) : S.Value}
