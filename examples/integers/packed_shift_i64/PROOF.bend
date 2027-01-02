import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.low_five(a):
  +a = a
  %B.low_shift(59n,5n,a) : {S.word(B.low(64n,B.shift(59n,a))) == S.word(_) : S.Value}
  {==}

def Safety.total(a):
  (S.Word{B.shift(59n,B.low(5n,a))},L.low_five(a))
