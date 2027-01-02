import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Shift.bend as H

def L.wrapped(a,n):
  +a = a
  +n = n
  %H.masked_left(8n,3n,a,n) : {S.word(B.low(8n,B.shift(B.low(3n,n),a))) == S.word(_) : S.Value}
  {==}

def Safety.total(a,n):
  (S.Word{B.low(8n,B.shift(B.low(3n,n),a))},{==})
