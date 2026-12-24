import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# "; did you mean `"
def question() -> List<&2,Nat>:
  [59n,32n,100n,105n,100n,32n,121n,111n,117n,32n,109n,101n,97n,110n,32n,96n]

# The name stands between the backquotes, and a question mark ends the hint.
law emit:
  for +xs: List<&2,Nat>
  for +name: List<&2,Nat>
  {Model.run(xs,name) == S.Good{S.Buffer{xs,S.concat(question(),S.concat(name,[96n,63n]))}} : S.Value}
