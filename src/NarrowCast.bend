import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CheckedCast.bend as K
import ./Groups.bend as F
import ./Narrowing.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./SignedOrder.bend as O
import ./Token.bend as T

# An arithmetic right shift after a left shift restores the original
# signed value exactly when it fits the remaining 1+k bits.
def sign(+n: Nat, +k: Nat, +x: Nat) ->
  {Z.high(Nat.add(n,k),B.shift(n,x)) == Z.high(k,x) : Bool}:
  +b = Nat.add(n,k)
  +a = B.shift(n,x)
  %Equal.sym(Bool,Z.high(b,a),Nat.is_ne(B.high(b,a),0n),F.large(b,a)) :
    {_ == Z.high(k,x) : Bool}
  %Equal.sym(Nat,B.high(b,a),B.high(k,x),G.drop(n,k,x)) :
    {Nat.is_ne(_,0n) == Z.high(k,x) : Bool}
  Equal.sym(Bool,Z.high(k,x),Nat.is_ne(B.high(k,x),0n),F.large(k,x))

def restore(+n: Nat, +k: Nat, +v: Nat) -> Nat:
  B.fill(Z.high(Nat.add(n,k),v),1n+k,n,B.high(n,v))

def roundtrip(+n: Nat, +k: Nat, +x: Nat) ->
  {restore(n,k,B.low(Nat.add(n,1n+k),B.shift(n,x))) == B.extend(k,n,B.low(1n+k,x)) : Nat}:
  +lo = B.low(1n+k,x)
  +v = B.shift(n,lo)
  %Equal.sym(Nat,B.low(Nat.add(n,1n+k),B.shift(n,x)),v,B.low_shift(n,1n+k,x)) :
    {restore(n,k,_) == B.extend(k,n,lo) : Nat}
  %sign(n,k,lo) : {restore(n,k,v) == B.fill(_,1n+k,n,lo) : Nat}
  +s = Z.high(Nat.add(n,k),v)
  %A.right_zero(n) : {B.fill(s,1n+k,n,B.high(_,v)) == B.fill(s,1n+k,n,lo) : Nat}
  %G.drop(n,0n,lo) :
    {B.fill(s,1n+k,n,B.high(Nat.add(n,0n),v)) == B.fill(s,1n+k,n,_) : Nat}
  {==}

def outcome(+k: Nat, +x: Nat) ->
  {S.cast_int(S.Exact{},k,S.word(x)) ==
   S.within(Nat.is_eq(B.extend(k,Nat.sub(63n,k),B.low(1n+k,x)),x),
            S.Good{S.Int{1n+k,B.low(1n+k,x)}}) : S.Value}:
  +v : S.Value = S.Good{S.Int{1n+k,B.low(1n+k,x)}}
  %N.restored(k,Nat.sub(63n,k),x,Z.high(k,x),{==},O.sign(k,x)) :
    {S.within(S.fits_int(k,S.word(x)),v) == S.within(_,v) : S.Value}
  {==}

def kept(+n: Nat, +k: Nat, +x: Nat,
         allowed: {S.bit(Nat.is_eq(restore(n,k,B.low(Nat.add(n,1n+k),B.shift(n,x))),x)) == S.bit(True{}) : S.Value}) ->
  {S.within(Nat.is_eq(B.extend(k,n,B.low(1n+k,x)),x),S.Good{S.Int{1n+k,B.low(1n+k,x)}}) ==
   S.Good{S.Int{1n+k,B.low(1n+k,x)}} : S.Value}:
  +v : S.Value = S.Good{S.Int{1n+k,B.low(1n+k,x)}}
  +ok = Nat.is_eq(restore(n,k,B.low(Nat.add(n,1n+k),B.shift(n,x))),x)
  %roundtrip(n,k,x) : {S.within(Nat.is_eq(_,x),v) == v : S.Value}
  K.kept(ok,v,T.yes(S.bit(ok),allowed))
