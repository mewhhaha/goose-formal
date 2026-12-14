import Base
import ./BucketIndex.bend as I
import ./Model.bend as Model
import ./Semantics.bend as S

law bucket:
  for +rows: List<&2,List<&2,Nat>>
  for +key: Nat
  for ok: I.Positive(63n,S.rows(rows))
  I.Correct(Model.run(rows,key),64n,S.bits64(key),S.rows(rows))
