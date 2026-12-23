import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def state(current: Nat,extra: Nat) -> S.Atom:
  S.Field{0n,S.Word{current},S.Field{1n,S.Word{extra},S.EmptyRecord{}}}

# The callee gets the same records and value in another order.
law relay:
  for +current: Nat
  for +extra: Nat
  for +last: Nat
  for +full: Bool
  for +value: Nat
  {Model.run(current,extra,last,full,value) == S.Good{state(Bool.pick(Nat,full,value,current),last)} : S.Value}
