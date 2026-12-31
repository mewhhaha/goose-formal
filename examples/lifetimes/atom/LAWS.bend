import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LifetimeWords.bend as A
import ./Signed.bend as Z

# The final right shift leaves a nonnegative signed word.
def Finished(+h: Nat, value: S.Value) -> Type:
  +x = H.mix(64n,B.value(A.prime()),h,B.high(29n,h))
  {value == S.word(B.half(H.finish(64n,31n,x))) : S.Value} &
    Z.Below(B.half(H.finish(64n,31n,x)),Z.weight(63n))

law key:
  for +root: Nat
  for +origin: Nat
  for +target: Nat
  for +bound: Nat
  for +component: Nat
  for +exact: Bool
  for +slotread: Bool
  for +byteview: Bool
  Finished(
    H.xor(64n,H.mix(64n,B.value(A.second_prime()),
      H.mix(64n,B.value(A.first_prime()),B.value(A.seed()),B.join(32n,root,origin)),B.join(32n,target,bound)),
      A.last(component,A.flags(exact,slotread,byteview))),
    Model.run(root,origin,target,bound,component,exact,slotread,byteview))
