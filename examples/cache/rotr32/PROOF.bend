import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.result(x,n):
  {==}

def Safety.total(x,n):
  +x = x
  +n = n
  (S.Word{L.rotate(x,n)},L.result(x,n))
