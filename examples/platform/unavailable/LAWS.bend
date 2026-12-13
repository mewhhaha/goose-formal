import Base
import ./Model.bend as Model

law disabled:
  {Model.run() == Some{False{}} : Maybe<&2, Bool>}
