import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Subtraction may consume a stored pattern only at the instruction width.
def wrong_width(+bits: List<&2,Bool>, +x: Nat, +rest: W.Stack, +ls: W.Locals, +st: W.State, m: Nat,
    bad: {Nat.is_eq(B.width(bits),32n) == False{} : Bool}) ->
  {W.step(W.Sub32{},W.Push{W.Full32{x},W.Push{W.Pattern{bits},rest}},ls,st,m) == W.Trap{} : W.Flow}:
  %Equal.sym(Bool,Nat.is_eq(B.width(bits),32n),False{},bad) :
    {W.push(Bool.pick(W.Slot,_,W.Full32{S.packed_result(S.Minus{},32n,bits,x)},W.Unknown{}),ls,rest,st) ==
     W.Trap{} : W.Flow}
  {==}

# The specialized all-ones slot is equivalent to its 32-bit pattern.
def ones(+x: Nat, +rest: W.Stack, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {W.step(W.Sub32{},W.Push{W.Full32{x},W.Push{W.Pattern{B.ones(32n)},rest}},ls,st,m) ==
   W.step(W.Sub32{},W.Push{W.Full32{x},W.Push{W.AllOnes32{},rest}},ls,st,m) : W.Flow}:
  {==}

def Target.execution(x,m):
  {==}
