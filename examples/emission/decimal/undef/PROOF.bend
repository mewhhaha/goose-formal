import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def line(+prefix: List<&2,Nat>,+x: Nat) -> P.Parts:
  P.PlainBytes{L.directive(),P.PlainName{prefix,B.low(64n,x),P.ClosingCall{[10n]}}}

def L.emit(xs,prefix,x):
  P.appended(line(prefix,x),xs,Nil{},(P.masked(64n,x),Unit{}))

def Safety.total(xs,prefix,x):
  +x = x
  +xs = xs
  +prefix = prefix
  (S.Buffer{xs,P.text(line(prefix,x))},L.emit(xs,prefix,x))
