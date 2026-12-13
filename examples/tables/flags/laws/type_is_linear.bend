import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./Model.bend as Model

# TF_LINEAR is bit three of the flags field. Missing IDs are false.
def field(row: List<&2,Nat>) -> Q.Test:
  Q.BitAt{S.cell(row,5n),3n,60n}

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(xs)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size)),Q.matches(field(S.row_at(xs,id))))

law classify:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
