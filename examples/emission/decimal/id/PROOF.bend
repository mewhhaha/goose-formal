import Base
import ./Bits.bend as B
import ./DecimalSigned.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,prefix,x):
  D.named(xs,prefix,B.low(64n,x),B.low_fits(64n,x))

def Safety.total(xs,prefix,x):
  +x = x
  +xs = xs
  +prefix = prefix
  (S.Buffer{xs,S.concat(prefix,S.signed_digits(B.low(64n,x)))},L.emit(xs,prefix,x))
