import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Wasm.bend as W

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

# Compare the compact result of the i64 mask and wrap with the
# integer operations on the same input and arbitrary pending operands.
def execute(x: Nat, ls: W.Locals, stack: W.Stack, state: W.State, m: Nat) -> W.Flow:
  arg : W.Stack = W.Push{W.Long{255n},W.Push{W.Wide{x},stack}}
  code : W.Code = W.Step{W.And64{},W.Step{W.Wrap64{},W.End{}}}
  W.exec(code,W.Run{ls,arg,state},m)

law exact:
  for +x: Nat
  for +ls: W.Locals
  for +stack: W.Stack
  for +state: W.State
  for +m: Nat
  {execute(x,ls,stack,state,m) ==
   W.Run{ls,W.Push{W.Small{B.low(32n,B.masked(64n,x,255n))},stack},state} : W.Flow}

def exact(x,ls,stack,state,m):
  +b = B.low(8n,x)
  %Equal.sym(Nat,B.masked(64n,x,255n),b,M.low_mask(8n,56n,x)) :
    {execute(x,ls,stack,state,m) == W.Run{ls,W.Push{W.Small{B.low(32n,_)},stack},state} : W.Flow}
  %Equal.sym(Nat,B.low(32n,b),b,M.retain(8n,24n,x)) :
    {execute(x,ls,stack,state,m) == W.Run{ls,W.Push{W.Small{_},stack},state} : W.Flow}
  {==}
