import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# g_base+
def base() -> List<&2,Nat>:
  [103n,95n,98n,97n,115n,101n,43n]

# A region is passed as its offset from the base pointer. The old bytes
# of the body stay, and the signed decimal text of the slot follows.
law emit:
  for +xs: List<&2,Nat>
  for +slot: Nat
  {Model.run(xs,slot) == S.Good{S.Buffer{xs,S.concat(base(),S.signed_digits(B.low(64n,slot)))}} : S.Value}
