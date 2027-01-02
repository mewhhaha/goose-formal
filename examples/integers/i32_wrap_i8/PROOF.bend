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
  %width : {S.i8(B.low(_,a)) == S.i8(Nat.mod(a,Z.weight(w))) : S.Value}
  %H.low(w,a) : {S.i8(_) == S.i8(Nat.mod(a,Z.weight(w))) : S.Value}
  {==}

def Safety.total(a):
  (S.Int{8n,B.low(8n,a)},{==})
