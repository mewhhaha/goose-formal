import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law transfer:
  for +val: Nat
  for +old: Nat
  for +current: Nat
  {Model.run(val, old, current) == S.Good{S.Field{0n,S.Word{current},S.Field{2n,S.Word{val},S.EmptyRecord{}}}} : S.Value}
