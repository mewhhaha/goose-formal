import Base
import ./Identifier.bend as D
import ./Model.bend as Model

law lexical:
  for +xs: List<&2,Nat>
  {Model.run(xs) == Some{D.name(xs)} : Maybe<&2,Bool>}
