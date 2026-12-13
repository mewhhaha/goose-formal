import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# Kind 7 is a reference. Kind 6 is a slice.
def rule(ok: Bool, +row: List<&2,Nat>) -> Q.Test:
  +kind = S.cell(row,0n)
  Q.Both{Q.Given{ok}, Q.Either{Q.EqualTo{kind,7n}, Q.EqualTo{kind,6n}}}

law classify:
  for +data: List<&2, List<&2, Nat>>
  for +id: Nat
  for valid: {Q.allowed(Z.compare(id,0n),Nat.is_lt(id,S.rows(data))) == S.bit(True{}) : S.Value}
  {Model.run(data,id) ==
    Some{Q.matches(rule(Cmp.is_ge(Z.compare(id,0n)),S.row_at(data,id)))} : Maybe<&2,Bool>}
