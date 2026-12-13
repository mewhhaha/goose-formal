import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./TypeQuery.bend as K
import ./Target.bend as Target

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  Q.compiled(K.flag_rule(Cmp.is_ge(Z.compare(id,0n)),Cmp.is_lt(Z.compare(id,size)),Laws.field(S.row_at(xs,id))),
    Nat.cmp(id,size),T.checks(Target.code()),S.Modulo{m})
