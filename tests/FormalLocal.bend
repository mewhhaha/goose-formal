import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./FormalEntry.bend as E
import ./FormalLimit.bend as L
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./SymbolThreshold.bend as H

# The even threshold is strictly below the all-ones pattern.
def below(+k: Nat,+g: List<&2,Nat>,+t: List<&2,Bool>,
          even: {B.expand(g,64n) == False{} <> t : List<&2,Bool>},
          width: {B.width(t) == k : Nat}) ->
  Z.Below(B.value(B.expand(g,64n)),Z.mask(1n+k)):
  %Equal.sym(List<&2,Bool>,B.expand(g,64n),False{} <> t,even) :
    Z.Below(B.value(_),Z.mask(1n+k))
  %width : Z.Below(Z.twice(B.value(t)),Z.mask(1n+_))
  B.doubled(B.value(t),Z.mask(B.width(t)),B.bounded(t))

def difference(e: Nat) -> {S.difference(64n,e,e) == 0n : Nat}:
  match e:
    case 0n: {==}
    case 1n+j: difference(j)

def empty(+e: Nat,+bits: Nat,same: {B.boundary(True{},bits) == e : Nat}) ->
  {S.safe(S.Plus{},63n,0n,S.bound_result(S.Minus{},64n,True{},bits,e)) == True{} : Bool}:
  %Equal.sym(Nat,S.bound_result(S.Minus{},64n,True{},bits,e),S.difference(64n,B.boundary(True{},bits),e),
    M.literal_result(S.Minus{},64n,True{},bits,e)) : {S.safe(S.Plus{},63n,0n,_) == True{} : Bool}
  %Equal.sym(Nat,B.boundary(True{},bits),e,same) :
    {S.safe(S.Plus{},63n,0n,S.difference(64n,_,e)) == True{} : Bool}
  %Equal.sym(Nat,S.difference(64n,e,e),0n,difference(e)) :
    {S.safe(S.Plus{},63n,0n,_) == True{} : Bool}
  {==}

def local(+e: Nat,+q: Nat,fit: Z.Below(e,Z.weight(64n)),
          neg: {Z.high(63n,e) == True{} : Bool},low: {Z.high(63n,q) == True{} : Bool},
          lt: Z.Below(q,e),add: {S.safe(S.Plus{},63n,0n,E.offset(e)) == True{} : Bool}) ->
  E.allowed([],0n,0n,e,q):
  %Equal.sym(Nat,B.low(64n,e),e,B.recover(64n,e,fit)) :
    E.premise(Z.compare(_,0n),Z.compare(_,q),[],0n,0n,_,q)
  %Equal.sym(Bool,Z.high(63n,e),True{},neg) :
    E.premise(Z.order(_,False{},e,0n),Z.order(_,Z.high(63n,q),e,q),[],0n,0n,e,q)
  %Equal.sym(Bool,Z.high(63n,q),True{},low) :
    E.premise(LT{},Z.order(True{},_,e,q),[],0n,0n,e,q)
  %Equal.sym(Cmp,Nat.cmp(e,q),GT{},O.greater(e,q,lt)) :
    E.premise(LT{},_,[],0n,0n,e,q)
  add

def edge(+k: Nat,+bits: Nat,width: {Nat.sub(64n,bits) == 1n+k : Nat},zero: {bits == 0n : Nat}) ->
  {B.boundary(True{},bits) == Z.mask(1n+k) : Nat}:
  %width : {B.shift(bits,Z.mask(Nat.sub(64n,bits))) == Z.mask(_) : Nat}
  %Equal.sym(Nat,bits,0n,zero) : {B.shift(_,Z.mask(Nat.sub(64n,bits))) == Z.mask(Nat.sub(64n,bits)) : Nat}
  {==}

def subzero(+e: Nat,+k: Nat,+bits: Nat,width: {Nat.sub(64n,bits) == 1n+k : Nat},
            +zero: {bits == 0n : Nat},same: {Z.mask(1n+k) == e : Nat}) ->
  {S.safe(S.Plus{},63n,0n,E.offset(e)) == True{} : Bool}:
  %zero : {S.safe(S.Plus{},63n,0n,S.bound_result(S.Minus{},64n,True{},_,e)) == True{} : Bool}
  empty(e,bits,Equal.trans(Nat,B.boundary(True{},bits),Z.mask(1n+k),e,edge(k,bits,width,zero),same))

def witness(+k: Nat,+g: List<&2,Nat>,+width: {k == 63n : Nat},tag: A.Truth(B.at(63n,B.expand(g,64n))),
            +t: List<&2,Bool>,even: {B.expand(g,64n) == False{} <> t : List<&2,Bool>},
            size: {B.width(t) == k : Nat}) ->
  (&e:Nat -> {e == Z.mask(1n+k) : Nat} & E.allowed([],0n,0n,e,B.value(B.expand(g,64n)))):
  +e = Z.mask(1n+k)
  (e,({==},local(e,B.value(B.expand(g,64n)),
    %width : Z.Below(e,Z.weight(1n+_)) R.self(e),
    %width : {Z.high(_,e) == True{} : Bool} G.highest(k),
    L.high(g,tag),below(k,g,t,even,size),
    subzero(e,k,0n,%Equal.sym(Nat,k,63n,width) : {64n == 1n+_ : Nat} {==},{==},{==}))))

def here() ->
  (&e:Nat -> {e == Z.mask(64n) : Nat} & E.allowed([],0n,0n,e,B.value(B.expand(H.groups(),64n)))):
  witness(63n,H.groups(),{==},Unit{},B.zeros(5n,True{} <>
    B.expand([123n,66n,127n,127n,127n,127n,127n,127n,1n],57n)),{==},{==})
