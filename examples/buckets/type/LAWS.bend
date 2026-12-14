import Base
import ./Bits.bend as B
import ./Mix.bend as M
import ./Bucket.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeHash.bend as T

law hash:
  for +kind: Nat
  for +element: Nat
  for +count: Nat
  for +flags: Nat
  for +decl: Nat
  {Model.run(kind,element,count,flags,decl) ==
   S.word(B.half(M.fold([kind,element,count,flags,T.last(Nat.is_eq(kind,5n),decl,0n)],
     64n,B.value(K.prime()),29n,B.value(K.seed())))) : S.Value}
