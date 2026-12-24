import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,id):
  P.appended(P.PlainName{L.front(),B.low(64n,id),P.ClosingBytes{L.last()}},xs,Nil{},(P.masked(64n,id),Unit{}))

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (S.Buffer{xs,L.text(id)},L.emit(xs,id))
