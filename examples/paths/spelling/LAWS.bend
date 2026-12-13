import Base
import ./Paths.bend as P
import ./Model.bend as Model

law path_spelling:
  for +data: List<&2, Nat>
  {Model.run(data) == Some{P.spelling(data)} : Maybe<&2, Bool>}

law syntax:
  for +data: List<&2, Nat>
  for ok: P.valid(data)
  {Model.run(data) == Some{P.spelled(data)} : Maybe<&2, Bool>}
