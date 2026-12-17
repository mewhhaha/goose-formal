import Base
import ./Model.bend as Model

def expected(image: Bool, array: Bool, fixed: Bool, variable: Bool, limited: Bool) -> Bool:
  Bool.or(image,Bool.and(array,Bool.not(Bool.or(fixed,Bool.or(variable,limited)))))

law region:
  for +image: Bool
  for +array: Bool
  for +fixed: Bool
  for +variable: Bool
  for +limited: Bool
  {Model.run(image,array,fixed,variable,limited) ==
   Some{expected(image,array,fixed,variable,limited)} : Maybe<&2,Bool>}
