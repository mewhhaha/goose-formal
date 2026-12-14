import Base
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,module,data,index):
  +module = module
  +data = data
  +index = index
  format : P.Format = P.Then{P.Procedure{P.name(module)},P.Then{P.Procedure{P.name(data)},
    P.Then{P.Byte{0n},P.Return{P.Unsigned{index}}}}}
  P.correct(format,xs,Nil{})

def Safety.total(xs,module,data,index):
  +xs = xs
  +module = module
  +data = data
  +index = index
  (S.Buffer{xs,L.bytes(module,data,index)},L.emit(xs,module,data,index))
