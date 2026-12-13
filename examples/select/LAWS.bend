import Base
import ./Model.bend as Model

law select_true:
  for yes: Bool
  for no: Bool
  {Model.run(True{}, yes, no) == Some{yes} : Maybe<&2, Bool>}

law select_false:
  for yes: Bool
  for no: Bool
  {Model.run(False{}, yes, no) == Some{no} : Maybe<&2, Bool>}
