import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Model.bend as Model

# The head of the specialization chain is the first column. An absent
# original has no chain, represented by the signed i64 sentinel -1.
def head(+rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Atom:
  +n = S.rows(rows)
  Bool.pick(S.Atom,K.valid(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n)),
    S.Word{S.cell(S.row_at(rows,id),0n)}, S.Limit{True{},0n})

law specialization:
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(rows,id) == S.Good{head(rows,id)} : S.Value}
