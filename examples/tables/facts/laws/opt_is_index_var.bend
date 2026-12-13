import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./Bits.bend as B
import ./Model.bend as Model

# OPT_FACT_INDEX_VAR is bit three of a 32-bit flags word.
def bit(n: Nat) -> Bool:
  B.test(3n,n)

def field(row: List<&2,Nat>) -> Q.Test:
  Q.BitAt{S.cell(row,0n),3n,28n}

def selected(+row: List<&2,Nat>) ->
  {Q.matches(field(row)) == bit(S.cell(row,0n)) : Bool}:
  {==}

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(xs)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size)),bit(S.cell(S.row_at(xs,id),0n)))

law classify:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
