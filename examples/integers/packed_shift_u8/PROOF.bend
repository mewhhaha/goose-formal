import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.low_five(a):
  +a = a
  %B.low_shift(3n,5n,a) : {S.word(B.low(8n,B.shift(3n,a))) == S.word(_) : S.Value}
  {==}

def Safety.total(a):
  (S.Word{B.shift(3n,B.low(5n,a))},L.low_five(a))
