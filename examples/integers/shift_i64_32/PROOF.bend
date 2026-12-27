import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Mask.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Shift.bend as H
import ./Signed.bend as Z

def count(+n: Nat) ->
  {B.low(6n,B.extend(31n,32n,n)) == B.low(6n,n) : Nat}:
  %M.lower(6n,26n,B.extend(31n,32n,n)) : {_ == B.low(6n,n) : Nat}
  %M.lower(6n,26n,n) : {B.low(6n,B.low(32n,B.extend(31n,32n,n))) == _ : Nat}
  %M.low_fill(Z.high(31n,n),32n,32n,n) :
    {B.low(6n,B.low(32n,B.extend(31n,32n,n))) == B.low(6n,_) : Nat}
  {==}

def L.wrapped(a,n,w,width):
  +a = a
  +n = n
  +w = w
  +v = B.shift(B.low(6n,B.extend(31n,32n,n)),a)
  %width : {S.word(B.low(_,v)) == S.word(Nat.mod(B.shift(Nat.mod(n,64n),a),Z.weight(w))) : S.Value}
  %H.masked_left(w,6n,a,n) : {S.word(B.low(w,v)) == S.word(_) : S.Value}
  %count(n) : {S.word(B.low(w,v)) == S.word(B.low(w,B.shift(_,a))) : S.Value}
  {==}

def Safety.total(a,n):
  (S.Word{B.low(64n,B.shift(B.low(6n,B.extend(31n,32n,n)),a))},{==})
