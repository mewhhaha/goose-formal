import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# Only a token before the end marker is inspected. Its kind must
# be T_EOF (0) and the lowest bit of its flags must be set.
def rule(active: Bool, +token: List<&2,Nat>) -> Q.Test:
  Q.Both{Q.Both{Q.Given{active},Q.EqualTo{S.cell(token,7n),0n}},Q.BitAt{S.cell(token,8n),0n,7n}}

def allowed(active: Bool, inside: Bool) -> S.Value:
  S.choose(S.bit(Bool.not(active)),S.bit(True{}),S.bit(inside))

def answer(+at: Nat, end: Nat, xs: List<&2,List<&2,Nat>>) -> Bool:
  Q.matches(rule(Cmp.is_lt(Z.compare(at,end)),S.row_at(xs,at)))

law fatal_eof:
  for +at: Nat
  for +end: Nat
  for +xs: List<&2,List<&2,Nat>>
  for ok: {allowed(Cmp.is_lt(Z.compare(at,end)),Nat.is_lt(at,S.rows(xs))) == S.bit(True{}) : S.Value}
  {Model.run(at,end,xs) == Some{answer(at,end,xs)} : Maybe<&2,Bool>}
