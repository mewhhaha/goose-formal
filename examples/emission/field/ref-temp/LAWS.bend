import Base
import ./Bits.bend as B
import ./DecimalCounter.bend as D
import ./Model.bend as Model
import ./Capture.bend as C
import ./Goose.bend as G
import ./Requires.bend as Requires
import ./Semantics.bend as S

# GRef g_v
def front() -> List<&2,Nat>:
  [71n,82n,101n,102n,32n,103n,95n,118n]

# =0;
def last() -> List<&2,Nat>:
  [61n,48n,59n,10n]

# The declaration uses the serial number from before the call, and so
# does the answer. The record keeps the next one.
law declare:
  for +xs: List<&2,Nat>
  for +serial: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,serial),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,serial) == D.saved(xs,B.low(64n,serial),S.sum(64n,B.low(64n,serial),1n),front(),last()) : S.Value}
