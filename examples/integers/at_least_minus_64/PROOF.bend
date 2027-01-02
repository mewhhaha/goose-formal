import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./SignedThreshold.bend as H

def L.lower(a):
  +a = a
  %H.lower32(a) : {Model.run(B.low(32n,a)) == Some{_} : Maybe<&2,Bool>}
  {==}

def Safety.total(a):
  (Bool.not(B.signed_below(B.digits(32n,a),B.zeros(6n,B.ones(26n)),False{})),{==})
