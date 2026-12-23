import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def state(current: Nat,extra: Nat) -> S.Atom:
  S.Field{0n,S.Word{current},S.Field{1n,S.Word{extra},S.EmptyRecord{}}}

# The log is only read, so the result is the state.
law note:
  for +last: Nat
  for +full: Bool
  for +current: Nat
  for +extra: Nat
  for +value: Nat
  {Model.run(last,full,current,extra,value) == S.Good{state(Bool.pick(Nat,full,value,current),last)} : S.Value}
