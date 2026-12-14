import Base
import ./PathBound.bend as D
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

def value(result: Maybe<&2,Bool>) -> S.Value:
  match result:
    case Some{b}:
      S.bit(b)
    case None{}:
      S.Fault{}

# Every finite successful search agrees with the membership theorem.
# With more visits than rows, even a failed lookup must have an answer.
law cutoff:
  for +n: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for ok: {L.condition(xs,0n,False{},a) == S.bit(True{}) : S.Value}
  D.Cutoff(S.rows(xs),n,
    Model.walk(n,S.put(7n,S.table(xs),S.blank()),S.word(a),S.word(b),S.word(a)),
    value(Model.run(xs,a,b)))
