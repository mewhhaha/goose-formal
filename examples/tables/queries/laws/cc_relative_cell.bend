import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Scalar.bend as U
import ./TypeQuery.bend as K
import ./Model.bend as Model

# A reference has relative storage when length_storage is nonnegative.
def threshold(id: Nat) -> Cmp:
  EQ{}

def rule(+row: List<&2,Nat>) -> K.Rule:
  U.relative(row)

def result(+data: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(data)
  +row = S.row_at(data,id)
  Bool.and(Cmp.is_ge(threshold(id)),K.decision(Z.high(63n,id),Z.high(63n,size),
    Nat.is_lt(id,size),rule(row),S.cell(row,0n)))

law classify:
  for +data: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(data,id) == Some{result(data,id)} : Maybe<&2,Bool>}
