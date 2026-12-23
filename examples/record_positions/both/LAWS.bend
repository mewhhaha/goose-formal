import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def result(last: Nat,full: Bool,current: Nat) -> S.Atom:
  S.Pair{S.Field{0n,S.Word{last},S.Field{1n,S.Bit{full},S.EmptyRecord{}}},S.Field{0n,S.Word{current},S.EmptyRecord{}}}

# The early return leaves the state and the flag unchanged.
law both:
  for +last: Nat
  for +full: Bool
  for +current: Nat
  for +value: Nat
  for +stop: Bool
  {Model.run(last,full,current,value,stop) ==
    S.Good{Bool.pick(S.Atom,stop,result(value,full,current),result(value,False{},value))} : S.Value}
