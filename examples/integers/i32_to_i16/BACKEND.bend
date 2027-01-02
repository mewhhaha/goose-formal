import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

# Wasm extends the low 16 bits of the i32 directly.
def Target.execution(a,m):
  +a = a
  %M.low_part(16n,16n,32n,Z.high(31n,a),a) :
    {S.i16(_) == S.i16(B.low(16n,B.extend(31n,32n,a))) : S.Value}
  {==}
