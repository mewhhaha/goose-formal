import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# References with zero length_storage and a nonnegative pool are packed.
def rule(ok: Bool, +row: List<&2,Nat>) -> Q.Test:
  +kind = S.cell(row,0n)
  Q.Both{Q.Both{Q.Both{Q.Given{ok}, Q.EqualTo{kind,7n}},
    Q.EqualTo{S.cell(row,11n),0n}}, Q.Nonnegative{S.cell(row,13n)}}

law classify:
  for +data: List<&2, List<&2, Nat>>
  for +id: Nat
  for valid: {Q.allowed(Z.compare(id,0n),Nat.is_lt(id,S.rows(data))) == S.bit(True{}) : S.Value}
  {Model.run(data,id) ==
    Some{Q.matches(rule(Cmp.is_ge(Z.compare(id,0n)),S.row_at(data,id)))} : Maybe<&2,Bool>}
