import Base
import ./ArraySymbol.bend as A
import ./Rows.bend as R
import ./Semantics.bend as S
import ./Tables.bend as T
import ./Target.bend as Target

def Target.execution(types,syms,facts,i,r,s,a,h,b,g,c,m):
  checks = Nat.sub(T.checks(Target.code()),4n)
  R.compiled(A.tests(types,syms,facts,i,checks),S.Modulo{m})
