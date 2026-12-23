import Base
import ./CodeSplit.bend as C
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndex.bend as I
import ./TypeIndexAfter.bend as F
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./Wasm.bend as W
import ./PA.bend as A
import ./PB.bend as D
import ./PN.bend as N
import ./PL.bend as L
import ./PK.bend as J
import ./PD.bend as Y
import ./PE.bend as U
import ./PZ.bend as Q
import ./PF.bend as V
import ./TypeIndexResize.bend as R
import ./Bits.bend as B

def prologue(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +main: W.Code) ->
  {X.ending(Target.code(),X.all(main,W.Run{W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit),m,limit) ==
   W.index_observe(X.all(C.take(20n,Target.code(),W.Block{main,C.after(21n,Target.code())}),W.Run{W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}},W.EmptyStack{},W.index_state(W.Plain{W.Saved{}},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit)) : S.Value}:
  {==}

# The visit starts with the comparison of the two lengths.
def test(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +one: W.Code, +two: W.Code) ->
  {X.checked(8n,W.Fork{Bool.not(Nat.is_eq(n,S.rows(t))),X.all(W.Block{one,two},W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})}}) ==
   X.all(W.Block{C.block(0n,X.main(Target.code())),W.Block{one,two}},W.Run{W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}

def short(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +one: W.Code, +two: W.Code) ->
  {X.checked(10n,W.Fork{Bool.not(Cmp.is_lt(Z.compare(S.rows(a),S.rows(t)))),W.Jump{0n,W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},
     X.all(W.Block{one,two},W.Run{W.SetAt{3n,W.Long{1024n},W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,X.grown(68n,d1,h1,a),W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit)}) ==
   X.all(X.stage(0n,41n,X.rebuild(Target.code()),W.Block{one,two}),W.Run{W.SetAt{11n,X.types(d0,h0,t),W.SetAt{11n,W.Frame{32n},W.SetAt{10n,W.Frame{0n},W.SetAt{0n,W.Mutable{r,0n,old},W.BaseLocals{}}}}},W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}
