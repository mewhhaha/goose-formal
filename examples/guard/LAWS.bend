import Base
import ./Model.bend as Model

law identity:
  for flag: Bool
  {Model.run(flag) == Some{flag} : Maybe<&2, Bool>}
