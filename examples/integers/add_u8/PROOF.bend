import Base
import ./Arithmetic.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def L.wrapped(a,b,n,width):
  +a = a
  +b = b
  +n = n
  %width : {S.word(S.sum(_,a,b)) == S.word(Nat.mod(Nat.add(a,b),Z.weight(n))) : S.Value}
  %A.addition(n,a,b) : {S.word(S.sum(n,a,b)) == S.word(_) : S.Value}
  {==}

def Safety.total(a,b):
  (S.Word{S.sum(8n,a,b)},{==})
