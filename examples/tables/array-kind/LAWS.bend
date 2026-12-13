import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# The slice kind (6) maps to A_SLICE (5). For every other kind the
# C generator returns the array_kind field from the same row.
def value(negative: Bool, past: Bool, kind: Nat, stored: Nat) -> Nat:
  slice = Bool.and(Bool.not(negative),Bool.and(Bool.not(past),Nat.is_eq(kind,6n)))
  Bool.pick(Nat,slice,5n,stored)

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  +row = S.row_at(xs,id)
  value(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(xs))),
    S.cell(row,0n),S.cell(row,9n))

# The helper itself handles a missing type, but the fallback field
# read does not. This law describes both defined and undefined inputs.
law array_kind:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == S.within(Nat.is_lt(id,S.rows(xs)),S.word(answer(xs,id))) : S.Value}
