import Base
import ./Bounds.bend as A
import ./ByteCursor.bend as B
import ./Edges.bend as E
import ./Enlarge.bend as L
import ./Positive.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z

# A loop over the elements of a table starts with one round more than the
# table has elements. Its index and its remaining rounds always add up to
# that number, so the rounds cannot run out before the index reaches the end.
def Left(rounds: Nat, +at: Nat, +size: Nat) -> Data:
  match rounds:
    case 0n:
      Empty
    case 1n+rest:
      {Nat.add(at,rest) == size : Nat}

# Before the end, the next index is exact and the invariant holds again.
def Turn(inside: Cmp, exact: Bool, +next: Nat, +rest: Nat, +size: Nat) -> Data:
  match inside exact:
    case LT{} True{}:
      Left(rest,next,size)
    case LT{} False{}:
      Empty
    case _ _:
      Unit

# The entry condition can only test the length as a signed word.
def sign(+size: Nat, ok: {Cmp.is_ge(Z.compare(size,0n)) == True{} : Bool}) -> {Z.high(63n,size) == False{} : Bool}:
  B.sign(Z.high(63n,size),size,
    %Equal.sym(Bool,Cmp.is_ge(Z.compare(size,0n)),True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value}
    {==})

def start(+size: Nat) -> Left(1n+size,0n,size):
  {==}

def finished(+at: Nat) -> {Nat.cmp(at,Nat.add(at,0n)) == EQ{} : Cmp}:
  match at:
    case 0n:
      {==}
    case 1n+i:
      finished(i)

def shift(at: Nat, +rest: Nat) -> {Nat.add(Nat.add(at,1n),rest) == Nat.add(at,1n+rest) : Nat}:
  match at:
    case 0n:
      {==}
    case 1n+i:
      %shift(i,rest) : {1n+Nat.add(Nat.add(i,1n),rest) == 1n+_ : Nat}
      {==}

def over(+exact: Bool, +next: Nat, +rest: Nat, +size: Nat) -> Turn(EQ{},exact,next,rest,size):
  match exact:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def within(+inside: Cmp, +next: Nat, +rest: Nat, +size: Nat, left: Left(rest,next,size)) ->
  Turn(inside,True{},next,rest,size):
  match inside:
    case LT{}:
      left
    case EQ{}:
      Unit{}
    case GT{}:
      Unit{}

def bounded(+size: Nat, small: {Z.high(63n,size) == False{} : Bool}) -> Z.Below(size,Z.weight(63n)):
  P.below(63n,size,
    %Equal.sym(Bool,Z.high(63n,size),False{},small) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==})

def step(+at: Nat, +rest: Nat, +inside: Cmp, fit: Z.Below(Nat.add(at,1n),Z.weight(63n)) & Z.Below(Nat.add(at,1n),Z.weight(63n)),
         left: {Nat.add(Nat.add(at,1n),rest) == Nat.add(at,1n+rest) : Nat}) ->
  Turn(inside,S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),1n+rest,Nat.add(at,1n+rest)):
  (p,q) = fit
  +size = Nat.add(at,1n+rest)
  %Equal.sym(Bool,S.safe(S.Plus{},63n,at,1n),True{},P.safe(63n,at,1n,p)) :
    Turn(inside,_,S.sum(64n,at,1n),1n+rest,size)
  %Equal.sym(Nat,S.sum(64n,at,1n),Nat.add(at,1n),P.residue(64n,at,1n,P.extend(63n,Nat.add(at,1n),q))) :
    Turn(inside,True{},_,1n+rest,size)
  within(inside,Nat.add(at,1n),1n+rest,size,left)

def room(+at: Nat, +rest: Nat, small: {Z.high(63n,Nat.add(at,1n+rest)) == False{} : Bool}) ->
  Z.Below(Nat.add(at,1n),Z.weight(63n)):
  A.first_addend(Nat.add(at,1n),rest,Z.weight(63n),
    %Equal.sym(Nat,Nat.add(Nat.add(at,1n),rest),Nat.add(at,1n+rest),shift(at,rest)) : Z.Below(_,Z.weight(63n))
    bounded(Nat.add(at,1n+rest),small))

def turn(+at: Nat, rest: Nat, +small: {Z.high(63n,Nat.add(at,rest)) == False{} : Bool}) ->
  Turn(Nat.cmp(at,Nat.add(at,rest)),S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,Nat.add(at,rest)):
  match rest:
    case 0n:
      %Equal.sym(Cmp,Nat.cmp(at,Nat.add(at,0n)),EQ{},finished(at)) :
        Turn(_,S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),0n,Nat.add(at,0n))
      over(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),0n,Nat.add(at,0n))
    case 1n+ +i:
      step(at,i,Nat.cmp(at,Nat.add(at,1n+i)),(room(at,i,small),room(at,i,small)),shift(at,i))

# One round of the loop, in the names that a proof has at hand.
def next(+rest: Nat, +at: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool},
         +left: {Nat.add(at,rest) == size : Nat}) ->
  Turn(Nat.cmp(at,size),S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,size):
  %left : Turn(Nat.cmp(at,_),S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,_)
  turn(at,rest,
    %Equal.sym(Nat,Nat.add(at,rest),size,left) : {Z.high(63n,_) == False{} : Bool}
    small)

# A value that passed a test for equality with a constant can be replaced.
def equal(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {b == a : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({1n+j == 0n : Nat},L.conflict(ok))
    case 1n+i 0n: Empty.absurd({0n == 1n+i : Nat},L.conflict(ok))
    case 1n+i 1n+j:
      %equal(i,j,ok) : {1n+j == 1n+_ : Nat}
      {==}
