import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./NarrowCast.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.outcome(a):
  N.outcome(7n,a)

def Safety.total(a,allowed):
  +a = a
  (S.Int{8n,B.low(8n,a)},
    Equal.trans(S.Value,S.cast_int(S.Exact{},7n,S.word(a)),
      S.within(Nat.is_eq(B.extend(7n,56n,B.low(8n,a)),a),S.i8(B.low(8n,a))),
      S.i8(B.low(8n,a)),L.outcome(a),N.kept(56n,7n,a,allowed)))

def Safety.satisfiable():
  (0n,{==})
