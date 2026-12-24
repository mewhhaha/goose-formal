import Base
import ./ConstantWrap.bend as Wrap
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Visits.bend as V

# Steps for generated proofs. A path that has found a number equal to a
# literal can settle every later test of that number by evaluation.
def apart(+c: Cmp, h: {EQ{} == c : Cmp}, other: {Cmp.is_eq(c) == False{} : Bool}) -> Empty:
  V.never(%other : {_ == True{} : Bool}
    %h : {Cmp.is_eq(_) == True{} : Bool}
    {==})

def equal(+a: Nat, +b: Nat, h: {EQ{} == Nat.cmp(a,b) : Cmp}) -> {b == a : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: Empty.absurd({1n+q == 0n : Nat},apart(LT{},h,{==}))
    case 1n+p 0n: Empty.absurd({0n == 1n+p : Nat},apart(GT{},h,{==}))
    case 1n+p 1n+q:
      %equal(p,q,h) : {1n+q == 1n+_ : Nat}
      {==}

def flag(~f: Nat -> Bool, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp}) -> {f(k) == f(x) : Bool}:
  %equal(x,k,h) : {f(k) == f(_) : Bool}
  {==}

def order(~f: Nat -> Cmp, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp}) -> {f(k) == f(x) : Cmp}:
  %equal(x,k,h) : {f(k) == f(_) : Cmp}
  {==}

# `(1 << n) - 1` does not overflow. The kernel would write out the power of
# two if it had to evaluate this test.
def mask(~g: Nat -> Nat, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp},
         small: Z.Below(g(k),63n), bound: Z.Below(g(k),63n), count: Z.Below(g(k),64n)) ->
  {True{} == S.safe(S.Minus{},63n,Wrap.power(g(x)),1n) : Bool}:
  +n = g(k)
  %equal(x,k,h) : {True{} == S.safe(S.Minus{},63n,Wrap.power(g(_)),1n) : Bool}
  %Equal.sym(Nat,Wrap.power(n),Z.weight(n),Wrap.packed(n,small,count)) :
    {True{} == S.safe(S.Minus{},63n,_,1n) : Bool}
  %Equal.sym(Nat,Z.weight(n),1n+Z.mask(n),Wrap.successor(n)) : {True{} == S.safe(S.Minus{},63n,_,1n) : Bool}
  Equal.sym(Bool,S.safe(S.Minus{},63n,1n+Z.mask(n),1n),True{},
    Wrap.positive(63n,Z.mask(n),T.sign(63n,Z.weight(n),T.small(n,63n,bound)),{==}))
