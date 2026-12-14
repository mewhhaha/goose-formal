import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def prime() -> List<&2,Bool>:
  B.expand([51n,3n,0n,0n,0n,32n],64n)

law finalize:
  for +h: Nat
  {Model.run(h) == S.word(B.half(H.finish(64n,31n,H.mix(64n,B.value(prime()),h,B.high(29n,h))))) : S.Value} &
  Z.Below(B.half(H.finish(64n,31n,H.mix(64n,B.value(prime()),h,B.high(29n,h)))),Z.weight(63n))
