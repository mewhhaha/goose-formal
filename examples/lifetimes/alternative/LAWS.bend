import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LifetimeWords.bend as A

law packed:
  for +root: Nat
  for +origin: Nat
  for +target: Nat
  for +bound: Nat
  for +component: Nat
  for +exact: Bool
  for +slotread: Bool
  for +byteview: Bool
  for +h: Nat
  {Model.run(root,origin,target,bound,component,exact,slotread,byteview,h) ==
   S.word(H.xor(64n,H.mix(64n,B.value(A.second_prime()),
     H.mix(64n,B.value(A.first_prime()),h,B.join(32n,root,origin)),B.join(32n,target,bound)),
     A.last(component,A.flags(exact,slotread,byteview)))) : S.Value}
