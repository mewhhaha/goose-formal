import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./FormalCases.bend as F
import ./FormalEntry.bend as E
import ./FormalLimit.bend as L
import ./FormalLocal.bend as Local
import ./Edges.bend as Edges
import ./FormalPath.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./SymbolThreshold.bend as H

def prior() -> List<&2,Nat>:
  [63n,123n,66n,127n,127n,127n,127n,127n,127n,1n]

def adjacent(+t: List<&2,Nat>) ->
  {B.value(B.expand(64n <> t,64n)) == 1n+B.value(B.expand(63n <> t,64n)) : Nat}:
  {==}

def distance(e: Nat) -> {S.difference(64n,1n+e,e) == 1n : Nat}:
  match e:
    case 0n: {==}
    case 1n+j: distance(j)

def less(+e: Nat,+q: Nat,neg: {Z.high(63n,e) == True{} : Bool},
         low: {Z.high(63n,q) == True{} : Bool},adj: {q == 1n+e : Nat}) ->
  {Z.compare(e,q) == LT{} : Cmp}:
  %Equal.sym(Bool,Z.high(63n,e),True{},neg) : {Z.order(_,Z.high(63n,q),e,q) == LT{} : Cmp}
  %Equal.sym(Bool,Z.high(63n,q),True{},low) : {Z.order(True{},_,e,q) == LT{} : Cmp}
  %Equal.sym(Nat,q,1n+e,adj) : {Nat.cmp(e,_) == LT{} : Cmp}
  O.less(e,1n+e,R.self(e))

def one(+e: Nat,+q: Nat,fit: Z.Below(e,Z.weight(64n)),+neg: {Z.high(63n,e) == True{} : Bool},
        low: {Z.high(63n,q) == True{} : Bool},+adj: {q == 1n+e : Nat}) ->
  E.allowed([F.row(0n,0n,7n)],0n,0n,e,q):
  +xs : List<&2,List<&2,Nat>> = [F.row(0n,0n,7n)]
  %Equal.sym(Nat,B.low(64n,e),e,B.recover(64n,e,fit)) :
    E.premise(Z.compare(_,0n),Z.compare(_,q),xs,0n,0n,_,q)
  %Equal.sym(Bool,Z.high(63n,e),True{},neg) :
    E.premise(Z.order(_,False{},e,0n),Z.compare(e,q),xs,0n,0n,e,q)
  %Equal.sym(Cmp,Z.compare(e,q),LT{},less(e,q,neg,low,adj)) :
    E.premise(LT{},_,xs,0n,0n,e,q)
  %Equal.sym(Nat,q,1n+e,adj) : P.valid(xs,0n,S.difference(64n,_,e))
  %Equal.sym(Nat,S.difference(64n,1n+e,e),1n,distance(e)) : P.valid(xs,0n,_)
  F.repeated()

def join(+a: List<&2,Nat>,+b: List<&2,Nat>,+t: List<&2,Nat>,
         left: {a == 63n <> t : List<&2,Nat>},right: {b == 64n <> t : List<&2,Nat>}) ->
  {B.value(B.expand(b,64n)) == 1n+B.value(B.expand(a,64n)) : Nat}:
  %Equal.sym(List<&2,Nat>,a,63n <> t,left) : {B.value(B.expand(b,64n)) == 1n+B.value(B.expand(_,64n)) : Nat}
  %Equal.sym(List<&2,Nat>,b,64n <> t,right) : {B.value(B.expand(_,64n)) == 1n+B.value(B.expand(63n <> t,64n)) : Nat}
  adjacent(t)

def follow(+a: List<&2,Nat>,+b: List<&2,Nat>,width: {B.width(B.expand(a,64n)) == 64n : Nat},
           sign: A.Truth(B.at(63n,B.expand(a,64n))),high: A.Truth(B.at(63n,B.expand(b,64n))),
           +t: List<&2,Nat>,left: {a == 63n <> t : List<&2,Nat>},right: {b == 64n <> t : List<&2,Nat>}) ->
  (&e:Nat -> {e == B.value(B.expand(a,64n)) : Nat} & E.allowed([F.row(0n,0n,7n)],0n,0n,e,B.value(B.expand(b,64n)))):
  +x = B.value(B.expand(a,64n))
  (x,({==},one(x,B.value(B.expand(b,64n)),L.fit(a,width),L.high(a,sign),L.high(b,high),join(a,b,t,left,right))))

def repeated() ->
  (&e:Nat -> {e == B.value(B.expand(prior(),64n)) : Nat} & E.allowed([F.row(0n,0n,7n)],0n,0n,e,B.value(B.expand(H.groups(),64n)))):
  follow(prior(),H.groups(),{==},Unit{},Unit{},
    [123n,66n,127n,127n,127n,127n,127n,127n,1n],{==},{==})

# At the threshold the very first cursor is final. The same out-of-range
# successor is rejected by FormalCases.reached when another hop is due.
def at_threshold(+q: Nat,fit: Z.Below(q,Z.weight(64n)),+neg: {Z.high(63n,q) == True{} : Bool}) ->
  E.allowed([F.row(0n,1n,7n)],0n,0n,q,q):
  +xs : List<&2,List<&2,Nat>> = [F.row(0n,1n,7n)]
  %Equal.sym(Nat,B.low(64n,q),q,B.recover(64n,q,fit)) :
    E.premise(Z.compare(_,0n),Z.compare(_,q),xs,0n,0n,_,q)
  %Equal.sym(Bool,Z.high(63n,q),True{},neg) :
    E.premise(Z.order(_,False{},q,0n),Z.order(_,_,q,q),xs,0n,0n,q,q)
  %Equal.sym(Cmp,Nat.cmp(q,q),EQ{},Edges.same(q)) :
    E.premise(LT{},_,xs,0n,0n,q,q)
  %Equal.sym(Nat,S.difference(64n,q,q),0n,Local.difference(q)) : P.valid(xs,0n,_)
  F.zero()

def boundary(+b: List<&2,Nat>,width: {B.width(B.expand(b,64n)) == 64n : Nat},
             sign: A.Truth(B.at(63n,B.expand(b,64n)))) ->
  (&e:Nat -> {e == B.value(B.expand(b,64n)) : Nat} & E.allowed([F.row(0n,1n,7n)],0n,0n,e,B.value(B.expand(b,64n)))):
  +q = B.value(B.expand(b,64n))
  (q,({==},at_threshold(q,L.fit(b,width),L.high(b,sign))))

def zero() ->
  (&e:Nat -> {e == B.value(B.expand(H.groups(),64n)) : Nat} &
    E.allowed([F.row(0n,1n,7n)],0n,0n,e,B.value(B.expand(H.groups(),64n)))):
  boundary(H.groups(),{==},Unit{})
