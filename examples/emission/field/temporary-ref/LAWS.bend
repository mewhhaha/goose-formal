import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./SearchCounter.bend as Q
import ./Semantics.bend as S

# A known channel returns its address and changes nothing. Otherwise the
# serial number counts up, the body declares a new reference to the
# value, and the answer is the number that the reference got.
law refer:
  for +xs: List<&2,Nat>
  for +serial: Nat
  for +channels: List<&2,List<&2,Nat>>
  for +value: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,serial,channels,value),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,serial,channels,value) == S.Good{Q.outcome(Q.found(channels,B.low(64n,value)),xs,B.low(64n,serial),channels,B.low(64n,value))} : S.Value}
