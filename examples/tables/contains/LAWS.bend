import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# The optimizer treats missing type information conservatively.
# Kinds 5 through 9 are array, slice, reference, struct and enum.
def possible(+kind: Nat) -> Bool:
  Bool.and(Nat.is_le(5n,kind), Nat.is_le(kind,9n))

def expected(+negative: Bool, +huge: Bool, +inside: Bool, kind: Nat) -> Bool:
  Bool.or(negative, Bool.or(huge, Bool.or(Bool.not(inside),possible(kind))))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(xs)
  expected(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size),S.cell(S.row_at(xs,id),0n))

law may_contain_array:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
