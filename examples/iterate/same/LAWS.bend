import Base
import ./Model.bend as Model
import ./Sequence.bend as Q

law compare:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  {Model.run(xs,ys) == Some{Q.equal(xs,ys)} : Maybe<&2,Bool>}

law identical:
  for +xs: List<&2,Nat>
  {Model.run(xs,xs) == Some{True{}} : Maybe<&2,Bool>}

law only:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for yes: {Model.run(xs,ys) == Some{True{}} : Maybe<&2,Bool>}
  {xs == ys : List<&2,Nat>}
