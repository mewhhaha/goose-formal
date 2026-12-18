import Base
import ./Semantics.bend as S
import ./SignedOp.bend as O
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,op,x):
  O.emit(xs,op,x)

def Safety.total(xs,op,x):
  +xs = xs
  +op = op
  +x = x
  (S.Buffer{xs,op <> O.bytes(x)},L.emit(xs,op,x))
