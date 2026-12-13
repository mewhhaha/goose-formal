import Base
import ./Paths.bend as P
import ./Model.bend as Model

law absolute_prefix:
  for +data: List<&2, Nat>
  {Model.run(data) == Some{P.absolute(data)} : Maybe<&2, Bool>}

law syntax:
  for +data: List<&2, Nat>
  for ok: P.valid(data)
  {Model.run(data) == Some{P.rooted(data)} : Maybe<&2, Bool>}
