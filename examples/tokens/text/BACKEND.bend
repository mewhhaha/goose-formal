import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TokenMachine.bend as M

def Target.execution(data,rows,i,record,data0,header0,data1,header1,m):
  +rows = rows
  +i = i
  M.branch(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),
    Nat.cmp(i,S.rows(rows)),data,S.row_at(rows,i))
