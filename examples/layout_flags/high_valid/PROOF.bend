import Base
import ./Bits.bend as B
import ./FlagField.bend as F
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.high(x):
  +x = x
  %F.observe(31n,0n,x) : {Model.run(x) == Some{_} : Maybe<&2,Bool>}
  {==}

def Safety.total(x):
  +x = x
  (B.test(31n,x),L.high(x))
