import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law transfer:
  for +old: Nat
  for +current: Nat
  for +val: Nat
  {Model.run(old, current, val) == S.Good{S.Field{0n,S.Word{current},S.Field{2n,S.Word{val},S.EmptyRecord{}}}} : S.Value}
