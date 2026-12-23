import Base
import ./Bits.bend as B
import ./CodeSplit.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndexMachine.bend as X
import ./Wasm.bend as W

def wipe(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +x: Nat, +rest: W.Code) ->
  {X.checked(12n,W.Fork{Cmp.is_lt(Z.compare(x,0n)),W.Trap{},X.checked(5n,
     X.all(rest,W.Run{X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{})),W.Push{W.Flag{True{}},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit))}) ==
   X.all(X.stage(42n,72n,X.rebuild(Target.code()),rest),W.Run{X.start(r,old,W.Long{x},W.Unknown{}),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Unknown{})},m,limit) : W.Flow}:
  {==}

def size(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +x: Nat, +rest: W.Code) ->
  {X.checked(1n,W.Fork{Z.high(32n,x),W.Trap{},
     X.all(rest,W.Run{X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),W.Push{W.Flag{Nat.is_gt(B.low(32n,x),0n)},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit)}) ==
   X.all(X.stage(114n,11n,X.rebuild(Target.code()),rest),W.Run{X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{})),W.Push{W.Flag{True{}},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit) : W.Flow}:
  {==}

def refill(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat,
    +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +x: Nat, +rest: W.Code, +more: Bool) ->
  {W.Fork{more,X.refilled(X.missing(x),B.low(32n,x),X.filled(X.missing(x),Target.code(),X.missing(x),X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),m),
     X.all(rest,W.Run{X.relinking(n,X.missing(x),X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{})))),W.EmptyStack{},W.index_state(X.frame(),X.fields(t,W.table_rows(X.filled(X.missing(x),Target.code(),X.missing(x),X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),m)),b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit)),W.Trap{}} ==
   X.all(X.stage(125n,21n,X.rebuild(Target.code()),rest),W.Run{X.sized(x,X.wiped(a,x,d1,h1,X.start(r,old,W.Long{x},W.Unknown{}))),W.Push{W.Flag{more},W.EmptyStack{}},W.index_state(X.frame(),X.fields(t,Nil{},b,n,d0,h0,d1,h1,d2,h2),X.filler())},m,limit) : W.Flow}:
  {==}
