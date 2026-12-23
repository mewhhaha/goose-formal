import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The answer comes with the final state.
law settle:
  for +full: Bool
  for +current: Nat
  for +value: Nat
  {Model.run(full,current,value) ==
    S.Good{S.Pair{S.Bit{Bool.not(full)},S.Field{0n,S.Word{Bool.pick(Nat,full,current,value)},S.EmptyRecord{}}}} : S.Value}
