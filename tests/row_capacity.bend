import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T

# Keep the quoted instructions, ABI inputs and original table. Vary only
# how many bytes remain between the arena cursor and its control block.
def room(n: Nat, state: W.State) -> W.State:
  match state:
    case W.Writing{sp,xs,ys,used,pos,spare,area}:
      W.Writing{sp,xs,ys,used,pos,n,area}
    case st: st

def run(+ls: W.Locals, m: Nat, n: Nat) -> S.Value:
  start : W.Flow = W.Run{ls,W.EmptyStack{},room(n,W.prepare(ls,W.initial(W.get(ls,0n))))}
  W.observe(W.limited_in(T.code(),start,m,10n,W.allowance(T.code())))
