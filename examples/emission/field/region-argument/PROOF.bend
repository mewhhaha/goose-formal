import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,slot):
  P.appended(P.PlainBytes{L.base(),P.ClosingNumber{B.low(64n,slot)}},xs,Nil{},P.masked(64n,slot))

def Safety.total(xs,slot):
  +xs = xs
  +slot = slot
  (S.Buffer{xs,S.concat(L.base(),S.signed_digits(B.low(64n,slot)))},L.emit(xs,slot))
