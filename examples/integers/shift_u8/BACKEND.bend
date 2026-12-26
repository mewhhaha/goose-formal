import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target

# The explicit mask leaves only three bits. Wasm's implicit five-bit
# mask preserves them, and the final truncation discards the upper 24 bits.
def Target.execution(a,n,m):
  +a = a
  +n = n
  +k = B.low(5n,B.masked(8n,n,7n))
  %M.retain(3n,2n,n) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(B.low(8n,B.shift(_,a))) : S.Value}
  %M.low_mask(3n,5n,n) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(B.low(8n,B.shift(B.low(5n,_),a))) : S.Value}
  %M.lower(8n,24n,B.shift(k,a)) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(_) : S.Value}
  {==}
