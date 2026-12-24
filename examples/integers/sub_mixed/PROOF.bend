import Base
import ./Bits.bend as B
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def L.value(a,b,allowed):
  +a = a
  +b = b
  K.exact(S.safe(S.Minus{},63n,S.bits64(a),b),S.difference(64n,S.bits64(a),b),T.yes(S.bit(S.safe(S.Minus{},63n,S.bits64(a),b)),allowed))

def Safety.total(a,b,allowed):
  (S.Word{S.difference(64n,S.bits64(a),b)},L.value(a,b,allowed))

def Safety.satisfiable():
  (0n,(0n,{==}))
