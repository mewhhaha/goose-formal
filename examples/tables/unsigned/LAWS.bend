import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./Model.bend as Model

# The optimizer asks whether an integer type is unsigned. A set
# TF_UNSIGNED flag is insufficient on a row of any other kind.
def integer(row: List<&2,Nat>) -> Q.Test:
  Q.EqualTo{S.cell(row,0n),3n}

def unsigned(row: List<&2,Nat>) -> Q.Test:
  Q.BitAt{S.cell(row,5n),0n,63n}

def rule(lo: Bool, hi: Bool, +row: List<&2,Nat>) -> Q.Test:
  Q.Both{K.flag_rule(lo,hi,integer(row)),unsigned(row)}

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(xs)
  +row = S.row_at(xs,id)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size)),
    Bool.and(Q.matches(integer(row)),Q.matches(unsigned(row))))

law classify:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
