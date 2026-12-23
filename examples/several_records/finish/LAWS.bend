import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def result(last: Nat,current: Nat,extra: Nat) -> S.Atom:
  S.Pair{S.Field{0n,S.Word{last},S.EmptyRecord{}},S.Field{0n,S.Word{current},S.Field{1n,S.Word{extra},S.EmptyRecord{}}}}

# The early return leaves the log unchanged.
law finish:
  for +last: Nat
  for +current: Nat
  for +extra: Nat
  for +stop: Bool
  {Model.run(last,current,extra,stop) ==
    S.Good{Bool.pick(S.Atom,stop,result(last,last,extra),result(extra,4n,extra))} : S.Value}
