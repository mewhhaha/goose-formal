import Base
import ./Semantics.bend as S
import ./Model.bend as M

law silent:
  {M.run() == S.bit(True{}) : S.Value}
