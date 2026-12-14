import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S

# 0x100000001B3, in seven-bit groups. The final XOR is specific to
# the lifetime checker. Both the input and result are word patterns.
def prime() -> List<&2,Bool>:
  B.expand([51n,3n,0n,0n,0n,32n],64n)

law hash_step:
  for +h: Nat
  for +part: Nat
  {Model.run(h,part) ==
   S.word(H.finish(64n,29n,H.mix(64n,B.value(prime()),h,part))) : S.Value}
