import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Target.bend as Target
import ./Model.bend as Model

# The compiler takes a masked i64 through i32.wrap_i64 and a final
# i32.and with 255. Neither operation changes the selected byte.
def emitted(x: Nat) -> Nat:
  B.low(8n,B.low(32n,B.masked(64n,x,255n)))

def same(+x: Nat) -> {emitted(x) == B.low(8n,x) : Nat}:
  +b = B.low(8n,x)
  %Equal.sym(Nat,B.masked(64n,x,255n),b,M.low_mask(8n,56n,x)) :
    {B.low(8n,B.low(32n,_)) == b : Nat}
  %Equal.sym(Nat,B.low(32n,b),b,M.retain(8n,24n,x)) :
    {B.low(8n,_) == b : Nat}
  M.retain(8n,0n,x)

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  %Equal.sym(Nat,emitted(x),B.low(8n,x),same(x)) :
    {S.Good{S.Buffer{xs,[_]}} == Model.run(xs,x) : S.Value}
  Equal.sym(S.Value,Model.run(xs,x),S.Good{S.Buffer{xs,[B.low(8n,x)]}},L.emit(xs,x))
