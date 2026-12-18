import Base
import ./Semantics.bend as S
import ./Model.bend as M

law silent:
  for code: Nat
  {M.run(code) == S.bit(True{}) : S.Value}
