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
  %M.low_part(8n,24n,32n,Z.high(31n,a),a) : {Model.run(a) == L.result(v,_) : S.Value}
  N.outcome(7n,v)

def Safety.total(a,allowed):
  +v = B.extend(31n,32n,a)
  (S.Int{8n,B.low(8n,v)},
    Equal.trans(S.Value,S.cast_int(S.Exact{},7n,S.word(v)),
      L.result(v,B.low(8n,v)),S.i8(B.low(8n,v)),N.outcome(7n,v),N.kept(56n,7n,v,allowed)))

def Safety.satisfiable():
  (0n,{==})
