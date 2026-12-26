import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.low_nibble(a):
  +a = a
  %B.low_shift(4n,4n,a) : {S.word(B.low(8n,B.shift(4n,a))) == S.word(_) : S.Value}
  {==}

def Safety.total(a):
  (S.Word{B.shift(4n,B.low(4n,a))},L.low_nibble(a))
