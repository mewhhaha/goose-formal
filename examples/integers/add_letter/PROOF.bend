import Base
import ./Arithmetic.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def L.wrapped(a,n,width):
  +a = a
  +n = n
  %width : {S.word(S.sum(_,a,32n)) == S.word(Nat.mod(Nat.add(a,32n),Z.weight(n))) : S.Value}
  %A.addition(n,a,32n) : {S.word(S.sum(n,a,32n)) == S.word(_) : S.Value}
  {==}

def Safety.total(a):
  (S.Word{S.sum(8n,a,32n)},{==})
