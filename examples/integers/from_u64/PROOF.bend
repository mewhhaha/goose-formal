import Base
import ./Bits.bend as B
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def L.value(a,allowed):
  +a = a
  %Equal.sym(S.Value,S.within(Bool.not(Z.high(31n,a)),S.word(a)),S.word(a),K.kept(Bool.not(Z.high(31n,a)),S.word(a),T.yes(S.bit(Bool.not(Z.high(31n,a))),allowed))) :
    {S.apply(~S.narrow,S.word(32n),_) == S.word(B.low(32n,a)) : S.Value}
  {==}

def Safety.total(a,allowed):
  (S.Word{B.low(32n,a)},L.value(a,allowed))

def Safety.satisfiable():
  (0n,{==})
