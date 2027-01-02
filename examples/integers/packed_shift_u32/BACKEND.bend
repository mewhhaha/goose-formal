import Base
import ./Bits.bend as B
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(a,m):
  {==}

def step(op: W.Instr,top: W.Slot,rest: W.Stack) -> W.Flow:
  W.step(op,W.Push{top,rest},W.BaseLocals{},W.Plain{W.Saved{}},0n)

def result(v: W.Slot) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}}

# i32.const -1 has its own representation. It can feed a byte
# mask, a word shift or the sign extension for a wide shift.
def byte() ->
  {step(W.And32{},W.Mask{},W.Push{W.AllOnes32{},W.EmptyStack{}}) == result(W.Small{255n}) : W.Flow}:
  {==}

def word(+x: Nat) ->
  {step(W.Shl32{},W.AllOnes32{},W.Push{W.Full32{x},W.EmptyStack{}}) ==
   result(W.Full32{B.low(32n,B.shift(31n,x))}) : W.Flow}:
  {==}

def extend() ->
  {step(W.ExtendS32{},W.AllOnes32{},W.EmptyStack{}) == result(W.Pattern{B.ones(64n)}) : W.Flow}:
  {==}

# A wrong-width count with the very same low bits is invalid.
def wrong_width(+x: Nat) ->
  {step(W.Shl32{},W.Pattern{B.ones(64n)},W.Push{W.Full32{x},W.EmptyStack{}}) == W.Trap{} : W.Flow} &
  {step(W.ExtendS32{},W.Pattern{B.ones(64n)},W.EmptyStack{}) == W.Trap{} : W.Flow} &
  {step(W.Shl64{},W.Pattern{B.ones(32n)},W.Push{W.Long{x},W.EmptyStack{}}) == W.Trap{} : W.Flow}:
  ({==},({==},{==}))
