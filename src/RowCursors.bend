import Base
import ./Bounds.bend as A
import ./Complement.bend as Twice
import ./Positive.bend as P
import ./Enlarge.bend as E
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as T

# Arithmetic for two cursors over one table. Keep the bit width
# symbolic until after the bounds on the sum have been proved.
def tick(i: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))

def increment(+k: Nat, +i: Nat, +n: Nat, before: Z.Below(i,n), small: {Z.high(k,n) == False{} : Bool}) ->
  {S.checked(S.safe(S.Plus{},k,i,1n),S.sum(1n+k,i,1n)) == S.word(1n+i) : S.Value}:
  +sign = Z.weight(k)
  can : Z.Below(Nat.add(i,1n),sign) =
    %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : Z.Below(_,sign)
    T.grow(1n+i,1n+n,sign,before,E.below(k,n,small))
  %A.swap(i,1n) : {S.checked(S.safe(S.Plus{},k,i,1n),S.sum(1n+k,i,1n)) == S.word(_) : S.Value}
  P.exact(k,i,1n,Twice.twice(Nat.add(i,1n),sign,can))

def low(+high: Bool, ok: {Bool.not(high) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def shorter(+k: Nat, +i: Nat, +n: Nat, at: Z.Below(i,1n+n), small: {Z.high(k,n) == False{} : Bool}) ->
  {Z.high(k,i) == False{} : Bool}:
  +bound = Z.weight(k)
  low(Z.high(k,i),
    %Equal.sym(Bool,Bool.not(Z.high(k,i)),Nat.is_lt(i,bound),Z.within(k,i)) : {_ == True{} : Bool}
    R.smaller(i,bound,T.grow(i,1n+n,bound,at,E.below(k,n,small))))

def signed(+i: Nat, +n: Nat, +small: {Z.high(63n,n) == False{} : Bool},
           low: Z.Below(i,1n+n)) -> {Z.compare(i,n) == Nat.cmp(i,n) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,i),False{},shorter(63n,i,n,low,small)) :
    {Z.order(_,Z.high(63n,n),i,n) == Nat.cmp(i,n) : Cmp}
  %Equal.sym(Bool,Z.high(63n,n),False{},small) : {Z.order(False{},_,i,n) == Nat.cmp(i,n) : Cmp}
  {==}

def lt(+i: Nat, +n: Nat, yes: {Nat.is_lt(i,n) == True{} : Bool}) -> Z.Below(i,n):
  R.below(i,n,%Equal.sym(Bool,Nat.is_lt(i,n),True{},yes) : A.Truth(_) Unit{})

def first(+i: Nat, +n: Nat, +small: {Z.high(63n,n) == False{} : Bool}, +here: {Nat.is_lt(i,n) == True{} : Bool}) ->
  {Cmp.is_lt(Z.compare(i,n)) == True{} : Bool}:
  %Equal.sym(Cmp,Z.compare(i,n),Nat.cmp(i,n),signed(i,n,small,A.weaken(i,n,lt(i,n,here)))) :
    {Cmp.is_lt(_) == True{} : Bool}
  here

def fits(high: Bool, ok: {S.bit(Bool.not(high)) == S.bit(True{}) : S.Value}) ->
  {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : P.Assert(_) Unit{})
