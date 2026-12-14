import Base
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,kind,data):
  +kind = kind
  +data = data
  format : P.Format = P.Then{P.Byte{kind},P.name(data)}
  P.correct(format,xs,Nil{})

def Safety.total(xs,kind,data):
  +xs = xs
  +kind = kind
  +data = data
  (S.Buffer{xs,L.bytes(kind,data)},L.emit(xs,kind,data))
