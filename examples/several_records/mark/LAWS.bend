import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# Both results are returned, in parameter order.
law mark:
  for +last: Nat
  for +current: Nat
  {Model.run(last,current) ==
    S.Good{S.Pair{S.Field{0n,S.Word{1n},S.EmptyRecord{}},S.Field{0n,S.Word{3n},S.EmptyRecord{}}}} : S.Value}
