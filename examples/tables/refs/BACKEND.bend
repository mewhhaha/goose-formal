import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Target.bend as Target
import ./Tables.bend as T

# Execution agreement includes the trapping path for a missing row.
def Target.execution(xs, id, record, data, header, m):
  +xs = xs
  +id = id
  Q.compiled(Laws.rule(Cmp.is_ge(Z.compare(id,0n)),S.row_at(xs,id)),
    Nat.cmp(id,S.rows(xs)),T.checks(Target.code()),S.Modulo{m})
