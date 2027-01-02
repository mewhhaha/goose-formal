import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.low_five(a):
  +a = a
  %B.low_shift(27n,5n,a) : {S.word(B.low(32n,B.shift(27n,a))) == S.word(_) : S.Value}
  {==}

def Safety.total(a):
  (S.Word{B.shift(27n,B.low(5n,a))},L.low_five(a))
