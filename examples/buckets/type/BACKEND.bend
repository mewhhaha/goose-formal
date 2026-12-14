import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TypeHash.bend as T

def Target.execution(k,e,c,f,d,m):
  +k = k
  T.select(S.Modulo{m},T.prefix(k,e,c,f),Nat.is_eq(k,5n),d,0n)
