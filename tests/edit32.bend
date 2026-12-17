import Base
import ./Wasm.bend as W
import ./Semantics.bend as S

# Reuse an address retained before the write, just as a borrowed row
# pointer can survive an assignment. The next row is adjacent.
def addr(k: Nat) -> W.Slot:
  W.Existing{0n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Column{8n,2n,W.Word{},W.Unknown{}}}},k}

def store(value: W.Slot, at: Nat, op: W.Instr) -> W.Flow:
  W.step(op,W.Push{value,W.Push{addr(at),W.EmptyStack{}}},W.BaseLocals{},
    W.Revising{W.Saved{},[[1n,2n,3n],[4n,5n,6n]]},0n)

def checked(value: W.Slot, +n: Nat) -> Type:
  {W.exec(W.Step{W.Get{0n},W.Step{W.Load32{4n},W.End{}}},
    W.step(W.Store32{0n},W.Push{value,W.Push{addr(4n),W.EmptyStack{}}},W.SetAt{0n,addr(0n),W.BaseLocals{}},
      W.Revising{W.Saved{},[[1n,2n,3n],[4n,5n,6n]]},0n),0n) ==
   W.Run{W.SetAt{0n,addr(0n),W.BaseLocals{}},W.Push{W.Full32{n},W.EmptyStack{}},
         W.Revising{W.Saved{},[[1n,n,3n],[4n,5n,6n]]}} : W.Flow}

def zero() -> checked(W.Flag{False{}},0n): {==}
def one() -> checked(W.Flag{True{}},1n): {==}
def small() -> checked(W.Small{37n},37n): {==}
def full() -> checked(W.Full32{257n},257n): {==}
def wrapped() -> checked(W.Offset{13n},13n): {==}
def pattern() -> checked(W.Pattern{[True{},False{},True{}]},5n): {==}
def partial() -> {store(W.Flag{True{}},4n,W.StoreByte{}) == W.Trap{} : W.Flow}: {==}
def misaligned() -> {store(W.Full32{7n},3n,W.Store32{0n}) == W.Trap{} : W.Flow}: {==}
def wrong_width() -> {store(W.Full32{7n},4n,W.Store32{4n}) == W.Trap{} : W.Flow}: {==}
def wrong_value() -> {store(W.Long{7n},4n,W.Store32{0n}) == W.Trap{} : W.Flow}: {==}
def pointer() -> {store(addr(0n),4n,W.Store32{0n}) == W.Trap{} : W.Flow}: {==}
