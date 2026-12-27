import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Shift.bend as H
import ./Signed.bend as Z

def L.wrapped(a,n,w,width):
  +a = a
  +n = n
  +w = w
  %width : {S.word(B.low(_,B.shift(B.low(3n,n),a))) == S.word(Nat.mod(B.shift(Nat.mod(n,8n),a),Z.weight(w))) : S.Value}
  %H.masked_left(w,3n,a,n) : {S.word(B.low(w,B.shift(B.low(3n,n),a))) == S.word(_) : S.Value}
  {==}

def Safety.total(a,n):
  (S.Word{B.low(8n,B.shift(B.low(3n,n),a))},{==})
