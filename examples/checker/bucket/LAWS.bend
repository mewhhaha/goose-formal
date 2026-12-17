import Base
import ./OperatorKey.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S

# Invalid indices contribute the all-ones word independently on each side.
# The right key incorporates the high 35 bits of the left key.
law buckets:
  for +xs: List<&2,List<&2,Nat>>
  for +op: Nat
  for +left: Nat
  for +right: Nat
  {Model.run(xs,op,left,right) == S.Good{K.result(0n,xs,op,left,right)} : S.Value}
