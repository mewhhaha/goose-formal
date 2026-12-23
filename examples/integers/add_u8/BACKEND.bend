import Base
import ./Bits.bend as B
import ./NarrowSum.bend as N
import ./Semantics.bend as S
import ./Target.bend as Target

# The compiled sum has 32 bits. The mask after it leaves the u8 sum.
def Target.execution(a,b,m):
  +a = a
  +b = b
  %N.byte(a,b) : {S.word(B.low(8n,S.sum(32n,a,b))) == S.word(_) : S.Value}
  {==}
