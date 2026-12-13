import Base
import ./Model.bend as Model

law no_events:
  for paths: Nat
  for setup: Bool
  {Model.run(paths, setup) == Some{False{}} : Maybe<&2, Bool>}
