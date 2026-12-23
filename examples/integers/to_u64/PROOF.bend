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
  %Equal.sym(S.Value,S.within(Bool.not(Z.high(31n,a)),S.word(a)),S.word(a),K.kept(Bool.not(Z.high(31n,a)),S.word(a),
      K.positive(Z.high(31n,a),a,T.yes(S.bit(Cmp.is_ge(Z.compare32(a,0n))),allowed)))) :
    {S.widen32(_) == S.word(B.extend(31n,32n,a)) : S.Value}
  {==}

def Safety.total(a,allowed):
  (S.Word{B.extend(31n,32n,a)},L.value(a,allowed))

def Safety.satisfiable():
  (0n,{==})
