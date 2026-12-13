import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./Target.bend as Target

def Target.execution(at,end,xs,record,data,m):
  +xs = xs
  +at = at
  Q.compiled(Laws.rule(Cmp.is_lt(Z.compare(at,end)),S.row_at(xs,at)),
    Nat.cmp(at,S.rows(xs)),T.checks(Target.code()),S.Modulo{m})
