import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# The first column holds the type kind. Zero is TY_UNKNOWN.
# A packed Wasm slice length always fits the signed length test.
def eligible(negative: Bool, huge: Bool, inside: Bool) -> Bool:
  Bool.and(Bool.not(negative), Bool.and(Bool.not(huge), inside))

def kind(+data: List<&2, List<&2, Nat>>, +id: Nat) -> Nat:
  +size = S.rows(data)
  Bool.pick(Nat, eligible(Z.high(63n,id), Z.high(63n,size), Nat.is_lt(id,size)),
    S.cell(S.row_at(data,id),0n), 0n)

law type_kind:
  for +data: List<&2, List<&2, Nat>>
  for +id: Nat
  {Model.run(data, id) == S.word(kind(data, id)) : S.Value}
