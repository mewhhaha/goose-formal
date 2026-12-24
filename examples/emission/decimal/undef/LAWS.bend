import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# "#undef "
def directive() -> List<&2,Nat>:
  [35n,117n,110n,100n,101n,102n,32n]

# One line removes the macro of a name and its number.
law emit:
  for +xs: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,prefix,x) ==
   S.Good{S.Buffer{xs,S.concat(directive(),S.concat(prefix,S.concat(S.signed_digits(B.low(64n,x)),[10n])))}} : S.Value}
