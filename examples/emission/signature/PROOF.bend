import Base
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,args,results):
  +args = args
  +results = results
  format : P.Format = P.Then{P.Byte{96n},P.Then{P.Unsigned{S.count(args)},
    P.Then{P.Raw{args},P.name(results)}}}
  P.correct(format,xs,Nil{})

def Safety.total(xs,args,results):
  +xs = xs
  +args = args
  +results = results
  (S.Buffer{xs,L.bytes(args,results)},L.emit(xs,args,results))
