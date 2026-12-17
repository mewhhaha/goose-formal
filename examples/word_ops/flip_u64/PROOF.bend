import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./MemoField.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TwoBits.bend as T

def inverse(+n: Nat, +x: Nat) ->
  {B.exclusive(n,x,Z.mask(n)) == B.value(B.xor(B.digits(n,x),T.ones(n))) : Nat}:
  %F.ones(n) : {B.exclusive(n,x,Z.mask(n)) == B.value(B.xor(B.digits(n,x),_)) : Nat}
  F.exclusive(n,x,Z.mask(n))

def L.complement(x):
  +x = x
  %inverse(64n,x) : {S.word(B.xor_negative(x,0n)) == S.word(_) : S.Value}
  %F.complement(x) : {S.word(B.xor_negative(x,0n)) == S.word(_) : S.Value}
  {==}
