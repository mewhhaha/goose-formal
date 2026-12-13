import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Model.bend as Model

# The relative-type test requires a nonnegative length_storage.
# Zero already implies that condition, so only two cases remain.
def eligible(storage: Nat, kind: Nat, length: Nat) -> Bool:
  Bool.or(Nat.is_eq(storage,1n),Bool.and(Nat.is_eq(kind,7n),Nat.is_eq(length,0n)))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n)),
    eligible(S.cell(row,10n),S.cell(row,0n),S.cell(row,11n)))

law encoded_scalar:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
