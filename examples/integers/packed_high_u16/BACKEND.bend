import Base
import ./Bits.bend as B
import ./Target.bend as Target
import ./Wasm.bend as W

# Wasm compares a zero-extended halfword with a whole i32 constant.
def Target.execution(a,m):
  {==}

def compare(pattern: List<&2,Bool>, x: Nat, m: Nat) -> W.Flow:
  W.step(W.Eq32{}, W.Push{W.Pattern{pattern},W.Push{W.Half{x},W.EmptyStack{}}},
    W.BaseLocals{}, W.Plain{W.Saved{}}, m)

# Ignoring the upper half would equate 65536 and zero.
def high(m: Nat) ->
  {compare(B.expand([0n,0n,4n],32n),0n,m) ==
   W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},W.Plain{W.Saved{}}} : W.Flow}:
  {==}

def short(x: Nat,m: Nat) -> {compare(B.ones(16n),x,m) == W.Trap{} : W.Flow}:
  {==}

def wide(x: Nat,m: Nat) -> {compare(B.ones(64n),x,m) == W.Trap{} : W.Flow}:
  {==}
