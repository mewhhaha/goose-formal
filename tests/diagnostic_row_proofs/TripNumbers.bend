import Base
import ./Semantics.bend as S
import ./Positive.bend as P
import ./Bounds.bend as A
import ./DistanceIndex.bend as I

def increment(+j: Nat,fit: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {S.sum(64n,j,1n) == 1n+j : Nat}:
  +small : {Nat.is_lt(Nat.add(j,1n),131n) == True{} : Bool} =
    %Equal.sym(Nat,Nat.add(j,1n),1n+j,A.swap(j,1n)) :
      {Nat.is_lt(_,131n) == True{} : Bool}
    I.widen(j,65n,130n,fit,{==})
  Equal.trans(Nat,S.sum(64n,j,1n),Nat.add(j,1n),1n+j,
    P.residue(64n,j,1n,P.extend(63n,Nat.add(j,1n),I.word(Nat.add(j,1n),small))),A.swap(j,1n))

# A logical input need not fit a Wasm length. Follow every bit of
# the bound and reject any out-of-range write even in that case.
def complement(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def closed(+i: Nat,bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {Nat.is_ge(i,65n) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_ge(i,65n),Bool.not(Nat.is_lt(i,65n)),complement(Nat.cmp(i,65n))) :
    {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(i,65n),False{},bad) : {Bool.not(_) == True{} : Bool}
  {==}
