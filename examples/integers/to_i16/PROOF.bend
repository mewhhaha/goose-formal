import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./NarrowCast.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.outcome(a):
  N.outcome(15n,a)

def Safety.total(a,allowed):
  +a = a
  (S.Int{16n,B.low(16n,a)},
    Equal.trans(S.Value,S.cast_int(S.Exact{},15n,S.word(a)),
      S.within(Nat.is_eq(B.extend(15n,48n,B.low(16n,a)),a),S.i16(B.low(16n,a))),
      S.i16(B.low(16n,a)),L.outcome(a),N.kept(48n,15n,a,allowed)))

def Safety.satisfiable():
  (0n,{==})
