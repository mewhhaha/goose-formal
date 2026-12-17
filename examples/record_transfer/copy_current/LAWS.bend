import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law transfer:
  for +val: Nat
  for +old: Nat
  {Model.run(val, old) == S.Good{S.Field{2n,S.Word{val},S.EmptyRecord{}}} : S.Value}
