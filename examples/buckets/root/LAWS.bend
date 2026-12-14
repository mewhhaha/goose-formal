import Base
import ./Bucket.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S

law bucket:
  for +x: Nat
  for +mask: Nat
  for ok: K.Allowed(63n,mask)
  {Model.run(x,mask) == S.word(K.select(64n,K.single(64n,29n,K.prime(),x),mask)) : S.Value}
