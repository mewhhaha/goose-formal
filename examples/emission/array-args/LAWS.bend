import Base
import ./ArrayArgsText.bend as T
import ./Model.bend as Model
import ./Semantics.bend as S

# The output is kind, count and prefix separated by commas. An absent
# row faults before any of the three decimal conversions.
law emit:
  for +xs: List<&2,List<&2,Nat>>
  for +pre: List<&2,Nat>
  for +id: Nat
  {Model.run(xs,pre,id) == T.text(xs,pre,id) : S.Value}
