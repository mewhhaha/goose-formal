import Base
import ./Model.bend as Model

law holiday:
  for weekday: Bool
  {Model.run(weekday, True{}) == Some{False{}} : Maybe<&2, Bool>}

law ordinary_day:
  for +weekday: Bool
  {Model.run(weekday, False{}) == Some{weekday} : Maybe<&2, Bool>}
