import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# g_v
def front() -> List<&2,Nat>:
  [103n,95n,118n]

# =
def last() -> List<&2,Nat>:
  [61n]

def text(+id: Nat) -> List<&2,Nat>:
  S.concat(front(),S.concat(S.signed_digits(B.low(64n,id)),last()))

# An assignment starts with the name of its variable. The old bytes of
# the body stay, and the rest of the record is not written.
law emit:
  for +xs: List<&2,Nat>
  for +id: Nat
  {Model.run(xs,id) == S.Good{S.Buffer{xs,text(id)}} : S.Value}
