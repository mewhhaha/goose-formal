import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The inputs list both records before the two values.
law total:
  for +last: Nat
  for +full: Bool
  for +more: Nat
  for +scale: Nat
  for +extra: Bool
  {Model.run(last,full,more,scale,extra) ==
    S.Good{S.Word{Bool.pick(Nat,extra,more,Bool.pick(Nat,full,last,scale))}} : S.Value}
