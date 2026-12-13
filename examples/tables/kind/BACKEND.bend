import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Tables.bend as T
import ./Target.bend as Target

def Target.execution(xs, id, record, data, header, m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  K.lookup_path(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),T.checks(Target.code()),
    Nat.cmp(id,n),S.cell(S.row_at(xs,id),0n),S.Word{0n})
