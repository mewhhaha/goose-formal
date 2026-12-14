import Base
import ./Links.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S

# The witness is the complete parent path, even if the lookup stops
# early. A scope counts as its own ancestor. Negative IDs never match.
law ancestors:
  for +xs: List<&2,List<&2,Nat>>
  for +inner: Nat
  for +outer: Nat
  for ok: {L.condition(xs,0n,False{},inner) == S.bit(True{}) : S.Value}
  (&ids:List<&2,Nat> -> L.Path(ids,xs,0n,False{},inner) &
    {Model.run(xs,inner,outer) == Some{L.contains(ids,outer)} : Maybe<&2,Bool>})
