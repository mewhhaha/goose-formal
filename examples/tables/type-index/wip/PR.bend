import Base
import ./CodeSplit.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndexMachine.bend as X
import ./Wasm.bend as W

def prologue(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +main: W.Code) ->
  {S.Fault{} == W.index_observe(X.all(C.take(20n,Target.code(),W.Block{main,C.after(21n,Target.code())}),W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit)) : S.Value}:
  {==}
