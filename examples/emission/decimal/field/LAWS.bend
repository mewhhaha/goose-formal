import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# A cache field is the tag, an equals sign, the number and a newline.
law emit:
  for +xs: List<&2,Nat>
  for +tag: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,tag,x) == S.Good{S.Buffer{xs,S.concat(tag,61n <> S.concat(S.signed_digits(x),[10n]))}} : S.Value}
