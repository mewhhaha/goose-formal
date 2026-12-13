import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Width.bend as X

def L.exact(x):
  X.unsigned_correct(x)

def Safety.total(x):
  +x = x
  (S.Word{L.size(x)},L.exact(x))
