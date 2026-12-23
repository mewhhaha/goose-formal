import Base
import ./CodeSplit.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndexMachine.bend as X
import ./Wasm.bend as W

def test(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +ls: W.Locals, +next: W.Code, +i: W.Instr) ->
  {W.Trap{} == X.all(W.Block{C.block(0n,X.main(Target.code())),W.Step{i,next}},W.Run{W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},ls}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}
