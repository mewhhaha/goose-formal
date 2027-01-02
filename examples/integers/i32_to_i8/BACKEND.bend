import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

# Wasm extends the low 8 bits of the i32 directly.
def Target.execution(a,m):
  +a = a
  %M.low_part(8n,24n,32n,Z.high(31n,a),a) :
    {S.i8(_) == S.i8(B.low(8n,B.extend(31n,32n,a))) : S.Value}
  {==}
