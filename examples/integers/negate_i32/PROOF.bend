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
  K.defined(S.safe(S.Minus{},31n,0n,a),S.difference(32n,0n,a),T.yes(S.binary(S.Eq{},S.Exact{},S.checked(S.safe(S.Minus{},31n,0n,a),S.difference(32n,0n,a)),S.checked(S.safe(S.Minus{},31n,0n,a),S.difference(32n,0n,a))),allowed))

def Safety.total(a,allowed):
  (S.Word{S.difference(32n,0n,a)},L.value(a,allowed))

def Safety.satisfiable():
  (0n,{==})
