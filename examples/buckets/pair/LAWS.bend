import Base
import ./Bucket.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S

law bucket:
  for +x: Nat
  for +y: Nat
  for +mask: Nat
  for ok: K.Allowed(63n,mask)
  {Model.run(x,y,mask) == S.word(K.select(64n,K.pair(64n,K.first(),K.second(),29n,x,y),mask)) : S.Value}
