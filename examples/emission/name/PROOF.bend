import Base
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,data):
  +data = data
  format : P.Format = P.name(data)
  P.correct(format,xs,Nil{})

def Safety.total(xs,data):
  +xs = xs
  +data = data
  (S.Buffer{xs,L.bytes(data)},L.emit(xs,data))
