import Base
import ./Model.bend as Model
import ./Semantics.bend as S

law one_job:
  {Model.run() == S.word(1n) : S.Value}
