import Base
import ./Model.bend as Model

law no_match:
  for path: Nat
  {Model.run(path) == Some{False{}} : Maybe<&2, Bool>}
