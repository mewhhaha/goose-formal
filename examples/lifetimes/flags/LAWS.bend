import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# Lifetime alternatives store the three independent flags in bits 0..2.
def flags(exact: Bool, slotread: Bool, byteview: Bool) -> Nat:
  Nat.add(Bool.pick(Nat,exact,1n,0n),
    Nat.add(Bool.pick(Nat,slotread,2n,0n),Bool.pick(Nat,byteview,4n,0n)))

law pack:
  for +exact: Bool
  for +slotread: Bool
  for +byteview: Bool
  {Model.run(exact,slotread,byteview) == S.word(flags(exact,slotread,byteview)) : S.Value}
