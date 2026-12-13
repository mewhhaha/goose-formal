import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# A nonnegative function node is a nonlocal effect target exactly
# when its flags word has bit 61 set. Every negative ID is a sentinel.
def rule(ok: Bool, row: List<&2,Nat>) -> Q.Test:
  Q.Both{Q.Given{ok},Q.HighBit{S.cell(row,1n),61n}}

law classify:
  for +data: List<&2, List<&2, Nat>>
  for +id: Nat
  for valid: {Q.allowed(Z.compare(id,0n),Nat.is_lt(id,S.rows(data))) == S.bit(True{}) : S.Value}
  {Model.run(data,id) ==
    Some{Q.matches(rule(Cmp.is_ge(Z.compare(id,0n)),S.row_at(data,id)))} : Maybe<&2,Bool>}
