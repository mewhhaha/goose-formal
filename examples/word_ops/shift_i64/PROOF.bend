import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Positive.bend as P
import ./Revision.bend as V
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def L.shift(x,count,ok):
  +x = x
  +count = count
  +small = Bool.not(Z.high(6n,count))
  +fits : {S.bit(small) == S.bit(True{}) : S.Value} =
    %Equal.sym(Bool,small,Nat.is_lt(count,64n),Z.within(6n,count)) :
      {S.bit(_) == S.bit(True{}) : S.Value} ok
  %Equal.sym(Bool,small,True{},V.bound(small,fits)) :
    {S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),
      S.apply(~S.narrow,S.word(6n),S.within(_,S.word(count)))) ==
     S.word(B.low(64n,B.shift(count,x))) : S.Value}
  %B.recover(6n,count,P.below(6n,count,fits)) :
    {S.word(B.low(64n,B.shift(B.low(6n,count),x))) == S.word(B.low(64n,B.shift(_,x))) : S.Value}
  {==}

def L.limit(x): {==}

def Safety.total(x,count,ok):
  +x = x
  +count = count
  (S.Word{B.low(64n,B.shift(count,x))},L.shift(x,count,ok))

def Safety.satisfiable():
  (1n,(63n,{==}))
