import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# A cache field is the tag, an equals sign, the number and a newline.
# This holds for any natural x. An i64 argument is its 64-bit pattern.
law emit:
  for +xs: List<&2,Nat>
  for +tag: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,tag,x) == S.Good{S.Buffer{xs,S.concat(tag,61n <> S.concat(S.signed_digits(x),[10n]))}} : S.Value}
