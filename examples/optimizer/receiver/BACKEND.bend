import Base
import ./ArraySymbol.bend as A
import ./LAWS.bend as L
import ./Rows.bend as R
import ./Semantics.bend as S
import ./Tables.bend as T
import ./Target.bend as Target

def Target.execution(types,syms,facts,i,field,pure,r,s,a,h,b,g,c,m):
  checks = Nat.sub(T.helper_checks(Target.code()),4n)
  local = A.tests(types,syms,facts,i,checks)
  R.compiled(R.either(R.given(pure),R.both(R.given(L.negative(field)),local)),S.Modulo{m})
