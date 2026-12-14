import Base
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Model.bend as Model
import ./Semantics.bend as S

law bucket:
  for +x: Nat
  for +y: Nat
  for +z: Nat
  for +count: Nat
  for ok: I.Positive(63n,S.bits64(count))
  I.Correct(Model.run(x,y,z,count),64n,
    I.triple(64n,K.first(),K.second(),K.prime(),29n,S.bits64(x),S.bits64(y),S.bits64(z)),S.bits64(count))
