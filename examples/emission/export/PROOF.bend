import Base
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,data,kind,index):
  +data = data
  +kind = kind
  +index = index
  format : P.Format = P.Then{P.Procedure{P.name(data)},
    P.Then{P.Byte{kind},P.Return{P.Unsigned{index}}}}
  P.correct(format,xs,Nil{})

def Safety.total(xs,data,kind,index):
  +xs = xs
  +data = data
  +kind = kind
  +index = index
  (S.Buffer{xs,L.bytes(data,kind,index)},L.emit(xs,data,kind,index))
