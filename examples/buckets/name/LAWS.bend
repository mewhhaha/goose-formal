import Base
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Model.bend as Model
import ./Semantics.bend as S

law bucket:
  for +rows: List<&2,List<&2,Nat>>
  for +x: Nat
  for +y: Nat
  for ok: I.Positive(63n,S.rows(rows))
  I.Correct(Model.run(rows,x,y),64n,
    K.pair(64n,K.first(),K.second(),31n,S.bits64(x),S.bits64(y)),S.rows(rows))
