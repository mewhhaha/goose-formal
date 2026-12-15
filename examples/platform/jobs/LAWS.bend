import Base
import ./Model.bend as Model
import ./Semantics.bend as S

law one_job:
  for requested: Nat
  {Model.run(requested) == S.word(1n) : S.Value}
