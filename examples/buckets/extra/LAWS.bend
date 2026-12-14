import Base
import ./Bucket.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S

law bucket:
  for +x: Nat
  for +mask: Nat
  {Model.run(x,mask) == S.word(K.select(64n,K.single(64n,32n,K.first(),x),mask)) : S.Value}
