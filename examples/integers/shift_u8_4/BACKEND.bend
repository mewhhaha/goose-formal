import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target

# The literal arrives as i64. Wrapping to i32, then u8, leaves its
# low three bits intact for the explicit and implicit count masks.
def count(+n: Nat) ->
  {B.low(5n,B.masked(8n,B.low(8n,B.low(32n,n)),7n)) == B.low(3n,n) : Nat}:
  +x = B.low(32n,n)
  +y = B.low(8n,x)
  %M.lower(3n,29n,n) : {B.low(5n,B.masked(8n,y,7n)) == _ : Nat}
  %M.lower(3n,5n,x) : {B.low(5n,B.masked(8n,y,7n)) == _ : Nat}
  %M.retain(3n,2n,y) : {B.low(5n,B.masked(8n,y,7n)) == _ : Nat}
  %M.low_mask(3n,5n,y) : {B.low(5n,B.masked(8n,y,7n)) == B.low(5n,_) : Nat}
  {==}

def Target.execution(a,m):
  +a = a
  +k = B.low(5n,B.masked(8n,B.low(8n,B.low(32n,4n)),7n))
  %count(4n) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(B.low(8n,B.shift(_,a))) : S.Value}
  %M.lower(8n,24n,B.shift(k,a)) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(_) : S.Value}
  {==}
