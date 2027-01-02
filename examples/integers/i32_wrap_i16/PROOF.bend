import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Shift.bend as H
import ./Signed.bend as Z

def L.wrapped(a,w,width):
  +a = a
  +w = w
  %width : {S.i16(B.low(_,a)) == S.i16(Nat.mod(a,Z.weight(w))) : S.Value}
  %H.low(w,a) : {S.i16(_) == S.i16(Nat.mod(a,Z.weight(w))) : S.Value}
  {==}

def Safety.total(a):
  (S.Int{16n,B.low(16n,a)},{==})
