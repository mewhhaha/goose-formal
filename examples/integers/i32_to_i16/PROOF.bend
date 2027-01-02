import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Mask.bend as M
import ./Model.bend as Model
import ./NarrowCast.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def L.outcome(a):
  +a = a
  +v = B.extend(31n,32n,a)
  %M.low_part(16n,16n,32n,Z.high(31n,a),a) : {Model.run(a) == L.result(v,_) : S.Value}
  N.outcome(15n,v)

def Safety.total(a,allowed):
  +v = B.extend(31n,32n,a)
  (S.Int{16n,B.low(16n,v)},
    Equal.trans(S.Value,S.cast_int(S.Exact{},15n,S.word(v)),
      L.result(v,B.low(16n,v)),S.i16(B.low(16n,v)),N.outcome(15n,v),N.kept(48n,15n,v,allowed)))

def Safety.satisfiable():
  (0n,{==})
