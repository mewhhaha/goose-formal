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
  +v = B.shift(B.low(5n,n),a)
  %width : {S.word(B.low(_,v)) == S.word(Nat.mod(B.shift(Nat.mod(n,32n),a),Z.weight(w))) : S.Value}
  %H.masked_left(w,5n,a,n) : {S.word(B.low(w,v)) == S.word(_) : S.Value}
  {==}

def Safety.total(a,n):
  (S.Word{B.low(32n,B.shift(B.low(5n,n),a))},{==})
