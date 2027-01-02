import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target

# The compiler first converts the i32 count to a byte, then masks it
# with 7. Wasm's own five-bit count mask preserves these three bits.
def count(+n: Nat) ->
  {B.low(5n,B.masked(8n,B.low(8n,n),7n)) == B.low(3n,n) : Nat}:
  +byte = B.low(8n,n)
  %M.lower(3n,5n,n) : {B.low(5n,B.masked(8n,byte,7n)) == _ : Nat}
  %M.retain(3n,2n,byte) : {B.low(5n,B.masked(8n,byte,7n)) == _ : Nat}
  %M.low_mask(3n,5n,byte) : {B.low(5n,B.masked(8n,byte,7n)) == B.low(5n,_) : Nat}
  {==}

def Target.execution(a,n,m):
  +a = a
  +n = n
  +k = B.low(5n,B.masked(8n,B.low(8n,n),7n))
  %count(n) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(B.low(8n,B.shift(_,a))) : S.Value}
  %M.lower(8n,24n,B.shift(k,a)) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(_) : S.Value}
  {==}
