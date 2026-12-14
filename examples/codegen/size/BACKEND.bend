import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeMachine.bend as M
import ./Tables.bend as T
import ./Target.bend as Target
import ./TypeRow.bend as R

def Target.execution(xs,id,wide,record,data,header,m):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  # One explicit check remains on the array mode after inlining.
  checks = Nat.sub(T.checks(Target.code()),1n)
  M.compiled(Z.compare(id,13n),R.negative(id),R.past(id,size),checks,Nat.cmp(id,size),
    S.row_at(xs,id),wide,S.Modulo{m})
