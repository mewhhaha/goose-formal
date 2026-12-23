import Base
import ./Bits.bend as B
import ./CodeSplit.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W
import ./TypeIndexMachine.bend as X

def doubled(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +y: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.double(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Long{y},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),48n,m) ==
   Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(x,S.multiply(64n,2n,S.rows(t))))),
     W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Long{y}},W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{B.low(64n,B.shift(1n,x))},W.Long{y}}) : W.IndexTurn}:
  {==}

def relinked(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +y: Nat, +r: Nat,
             +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{x},W.Long{y},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),48n,m) ==
   Bool.pick(W.IndexTurn,Cmp.is_ge(Z.compare(x,y)),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Long{y}},
     X.again(X.both(X.nested(Target.callee180(),a,b,x,r,d1,h1,d2,h2,m)),
       X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,x,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,x,r,d1,h1,d2,h2,m)),
         n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,x,1n)},W.Long{y})) : W.IndexTurn}:
  {==}

def appended(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat,
             +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},x,y,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),48n,m) ==
   Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(Z.compare(n,S.rows(t)))),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},
     W.BadIndex{}) : W.IndexTurn}:
  {==}
