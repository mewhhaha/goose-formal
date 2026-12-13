import Base
import ./Model.bend as Model

law stopped:
  for needs_serial: Bool
  {Model.run(needs_serial) == Some{needs_serial} : Maybe<&2, Bool>}
