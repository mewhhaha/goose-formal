import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.specialization(rows,id):
  +rows = rows
  +id = id
  +n = S.rows(rows)
  K.lookup_safe(Z.high(63n,id),Z.high(63n,n),id,n,S.cell(S.row_at(rows,id),0n),S.Limit{True{},0n})

def Safety.total(rows,id):
  +rows = rows
  +id = id
  (Laws.head(rows,id),Laws.specialization(rows,id))
