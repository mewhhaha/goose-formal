import Base
import ./DecimalSigned.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,tag,x):
  D.field(xs,tag,61n,10n,x)

def Safety.total(xs,tag,x):
  +x = x
  +xs = xs
  +tag = tag
  (S.Buffer{xs,S.concat(tag,61n <> S.concat(S.signed_digits(x),[10n]))},L.emit(xs,tag,x))
