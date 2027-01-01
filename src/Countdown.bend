import Base
import ./Bounds.bend as A
import ./ByteCursor.bend as B
import ./ByteWord.bend as Y
import ./Bits.bend as L
import ./ConstantWrap.bend as X
import ./Edges.bend as E
import ./Enlarge.bend as N
import ./LinkedGuard.bend as K
import ./Positive.bend as P
import ./RootPath.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Visits.bend as V
import ./SignedOrder.bend as O
import ./SignedGroups.bend as G
import ./Threshold.bend as T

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

def plus(n: Nat) -> {Nat.add(n,1n) == 1n+n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %plus(i) : {1n+Nat.add(i,1n) == 1n+_ : Nat}
      {==}

def bounded(+size: Nat, small: {Z.high(63n,size) == False{} : Bool}) -> Z.Below(size,Z.weight(63n)):
  P.below(63n,size,
    %Equal.sym(Bool,Z.high(63n,size),False{},small) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
    {==})

# A lookup returns base plus an index, or base plus the old length
# after an append. One bound on the mathematical endpoint covers both.
def endpoint(+base: Nat,+size: Nat,ok: {Bool.not(Z.high(63n,Nat.add(base,size))) == True{} : Bool}) ->
  {S.safe(S.Plus{},63n,base,size) == True{} : Bool}:
  +n = Nat.add(base,size)
  P.safe(63n,base,size,bounded(n,B.low(Z.high(63n,n),ok)))

def offset(+base: Nat,+i: Nat,+size: Nat,at: {Nat.cmp(i,size) == LT{} : Cmp},
           ok: {Bool.not(Z.high(63n,Nat.add(base,size))) == True{} : Bool}) ->
  {S.safe(S.Plus{},63n,base,i) == True{} : Bool}:
  +n = Nat.add(base,size)
  +h = Z.weight(63n)
  P.safe(63n,base,i,T.grow(Nat.add(base,i),n,h,A.offset_below(base,i,size,B.under(i,size,at)),
    A.weaken(n,h,bounded(n,B.low(Z.high(63n,n),ok)))))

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

# An index below the size, in the form of the comparison itself.
def less(c: Cmp, below: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({EQ{} == LT{} : Cmp},V.never(below))
    case GT{}:
      Empty.absurd({GT{} == LT{} : Cmp},V.never(below))

# A value that passed a test for equality with a constant can be replaced.
def equal(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {b == a : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({1n+j == 0n : Nat},N.conflict(ok))
    case 1n+i 0n: Empty.absurd({0n == 1n+i : Nat},N.conflict(ok))
    case 1n+i 1n+j:
      %equal(i,j,ok) : {1n+j == 1n+_ : Nat}
      {==}

# A loop that counts down from the length has one round more than its index.
def Down(rounds: Nat, +at: Nat, +size: Nat) -> Type:
  match rounds:
    case 0n:
      Empty
    case 1n+rest:
      {rest == at : Nat} & Z.Below(rest,1n+size)

# Above zero, the next index is exact and names an element.
def Back(positive: Cmp, exact: Bool, +next: Nat, +rest: Nat, +size: Nat) -> Type:
  match positive exact:
    case GT{} True{}:
      Down(rest,next,size) & {Nat.cmp(next,size) == LT{} : Cmp}
    case GT{} False{}:
      Empty
    case _ _:
      Unit

def reflexive(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      reflexive(i)

def last(+size: Nat) -> Down(1n+size,size,size):
  ({==},reflexive(size))

def lower(at: Nat, size: Nat, fit: Z.Below(at,size)) -> Z.Below(at,1n+size):
  match at size:
    case _ 0n:
      Empty.absurd(Z.Below(at,1n),fit)
    case 0n 1n+n:
      Unit{}
    case 1n+i 1n+n:
      lower(i,n,fit)

def below(+at: Nat, +size: Nat, fit: Z.Below(1n+at,1n+size), small: {Z.high(63n,size) == False{} : Bool}) ->
  {Z.high(63n,1n+at) == False{} : Bool}:
  Y.shorter(63n,0n,1n+at,size,fit,small)

def back(+at: Nat, +size: Nat, +exact: Bool, sure: {exact == True{} : Bool}, high: {Z.high(63n,1n+at) == False{} : Bool},
         fit: Z.Below(at,size) & Z.Below(at,size)) ->
  Back(Z.compare(1n+at,0n),exact,S.difference(64n,1n+at,1n),1n+at,size):
  (p,q) = fit
  %Equal.sym(Nat,S.difference(64n,at,0n),at,X.sub_zero(64n,at)) :
    Back(Z.compare(1n+at,0n),exact,_,1n+at,size)
  %Equal.sym(Bool,exact,True{},sure) : Back(Z.compare(1n+at,0n),_,at,1n+at,size)
  %Equal.sym(Bool,Z.high(63n,1n+at),False{},high) : Back(Z.order(_,False{},1n+at,0n),True{},at,1n+at,size)
  (({==},lower(at,size,q)),O.less(at,size,p))

def ended(+exact: Bool, +next: Nat, +rest: Nat, +size: Nat) -> Back(EQ{},exact,next,rest,size):
  Unit{}

def twice(n: Nat, size: Nat, fit: Z.Below(n,size)) -> Z.Below(n,size) & Z.Below(n,size):
  match n size:
    case _ 0n:
      Empty.absurd(Z.Below(n,0n) & Z.Below(n,0n),fit)
    case 0n 1n+m:
      (Unit{},Unit{})
    case 1n+i 1n+m:
      twice(i,m,fit)

def exact(+k: Nat, +at: Nat, one: {Z.high(k,1n) == False{} : Bool}, high: {Z.high(k,1n+at) == False{} : Bool}) ->
  {S.safe(S.Minus{},k,1n+at,1n) == True{} : Bool}:
  X.positive(k,at,high,one)

def above(+at: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool}, fit: Z.Below(at,size) & Z.Below(at,size),
          same: Z.Below(at,size) & Z.Below(at,size)) ->
  Back(Z.compare(1n+at,0n),S.safe(S.Minus{},63n,1n+at,1n),S.difference(64n,1n+at,1n),1n+at,size):
  (p,q) = fit
  back(at,size,S.safe(S.Minus{},63n,1n+at,1n),exact(63n,at,{==},below(at,size,p,small)),below(at,size,q,small),same)

def copied(+at: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool}, fit: Z.Below(at,size) & Z.Below(at,size)) ->
  Back(Z.compare(1n+at,0n),S.safe(S.Minus{},63n,1n+at,1n),S.difference(64n,1n+at,1n),1n+at,size):
  (p,q) = fit
  above(at,size,small,twice(at,size,p),twice(at,size,q))

def from(rest: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool}, fit: Z.Below(rest,1n+size)) ->
  Back(Z.compare(rest,0n),S.safe(S.Minus{},63n,rest,1n),S.difference(64n,rest,1n),rest,size):
  match rest:
    case 0n:
      ended(S.safe(S.Minus{},63n,0n,1n),S.difference(64n,0n,1n),0n,size)
    case 1n+ +i:
      copied(i,size,small,twice(i,size,fit))

# One round of a loop that counts down.
def previous(+rest: Nat, +at: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool},
             left: Down(1n+rest,at,size)) ->
  Back(Z.compare(at,0n),S.safe(S.Minus{},63n,at,1n),S.difference(64n,at,1n),rest,size):
  (e,f) = left
  %e : Back(Z.compare(_,0n),S.safe(S.Minus{},63n,_,1n),S.difference(64n,_,1n),rest,size)
  from(rest,size,small,f)

# A number that a round increases by at most one. With the rounds that are left
# it never exceeds the length plus one, so it stays an i64 if that is one.
def Tally(exact: Bool, +next: Nat, +rest: Nat, +size: Nat) -> Type:
  match exact:
    case True{}:
      Z.Below(Nat.add(next,rest),2n+size)
    case False{}:
      Empty

def none(+size: Nat) -> Z.Below(Nat.add(0n,1n+size),2n+size):
  reflexive(size)

# The entry condition says that the length plus one is an i64.
def longer(+size: Nat, +small: {Z.high(63n,size) == False{} : Bool}, fits: {S.safe(S.Plus{},63n,size,1n) == True{} : Bool}) ->
  {Z.high(63n,Nat.add(size,1n)) == False{} : Bool}:
  B.low(Z.high(63n,Nat.add(size,1n)),
    %B.room(63n,size,0n,small,{==}) : {_ == True{} : Bool}
    fits)

def onward(at: Nat, +rest: Nat) -> {Nat.add(at,1n+rest) == 1n+Nat.add(at,rest) : Nat}:
  match at:
    case 0n:
      {==}
    case 1n+i:
      %Equal.sym(Nat,Nat.add(i,1n+rest),1n+Nat.add(i,rest),onward(i,rest)) :
        {1n+_ == 2n+Nat.add(i,rest) : Nat}
      {==}

# The same for a number that starts at one, which needs the length plus two.
def longer_two(+size: Nat, +small: {Z.high(63n,size) == False{} : Bool}, fits: {S.safe(S.Plus{},63n,size,2n) == True{} : Bool}) ->
  {Z.high(63n,Nat.add(1n+size,1n)) == False{} : Bool}:
  %onward(size,1n) : {Z.high(63n,_) == False{} : Bool}
  B.low(Z.high(63n,Nat.add(size,2n)),
    %B.room(63n,size,1n,small,{==}) : {_ == True{} : Bool}
    fits)

# A round can also set the number back to zero or one.
def second(x: Nat, +y: Nat, +size: Nat, fit: Z.Below(Nat.add(x,y),size)) -> Z.Below(y,size):
  match x size:
    case 0n _:
      fit
    case 1n+i 0n:
      Empty.absurd(Z.Below(y,0n),fit)
    case 1n+ +i 1n+ +n:
      second(i,y,1n+n,lower(Nat.add(i,y),n,fit))

def one(+rest: Nat, +at: Nat, +size: Nat, left: Z.Below(Nat.add(at,1n+rest),2n+size)) -> Z.Below(Nat.add(1n,rest),2n+size):
  second(at,1n+rest,2n+size,left)

def zero(+rest: Nat, +at: Nat, +size: Nat, left: Z.Below(Nat.add(at,1n+rest),2n+size)) -> Z.Below(Nat.add(0n,rest),2n+size):
  lower(rest,1n+size,second(at,1n+rest,2n+size,left))

def together(+at: Nat, +rest: Nat, +size: Nat, left: Z.Below(Nat.add(at,1n+rest),2n+size)) ->
  Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size):
  %Equal.sym(Nat,Nat.add(Nat.add(at,1n),rest),Nat.add(at,1n+rest),shift(at,rest)) : Z.Below(_,2n+size)
  left

def among(+at: Nat, +rest: Nat, +size: Nat, small: {Z.high(63n,Nat.add(size,1n)) == False{} : Bool},
          left: Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size)) -> Z.Below(Nat.add(at,1n),Z.weight(63n)):
  bounded(Nat.add(at,1n),
    Y.shorter(63n,0n,Nat.add(at,1n),1n+size,A.first_addend(Nat.add(at,1n),rest,2n+size,left),
      %plus(size) : {Z.high(63n,_) == False{} : Bool}
      small))

def tallied(+at: Nat, +rest: Nat, +size: Nat, p: Z.Below(Nat.add(at,1n),Z.weight(63n)), q: Z.Below(Nat.add(at,1n),Z.weight(63n)),
            left: Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size)) ->
  Tally(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,size):
  %Equal.sym(Bool,S.safe(S.Plus{},63n,at,1n),True{},P.safe(63n,at,1n,p)) : Tally(_,S.sum(64n,at,1n),rest,size)
  %Equal.sym(Nat,S.sum(64n,at,1n),Nat.add(at,1n),P.residue(64n,at,1n,P.extend(63n,Nat.add(at,1n),q))) :
    Tally(True{},_,rest,size)
  left

def shared(+at: Nat, +rest: Nat, +size: Nat, +small: {Z.high(63n,Nat.add(size,1n)) == False{} : Bool},
           left: Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size) & Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size),
           same: Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size)) ->
  Tally(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,size):
  (p,q) = left
  tallied(at,rest,size,among(at,rest,size,small,p),among(at,rest,size,small,q),same)

def spread(+at: Nat, +rest: Nat, +size: Nat, +small: {Z.high(63n,Nat.add(size,1n)) == False{} : Bool},
           left: Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size) & Z.Below(Nat.add(Nat.add(at,1n),rest),2n+size)) ->
  Tally(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,size):
  (p,q) = left
  shared(at,rest,size,small,twice(Nat.add(Nat.add(at,1n),rest),2n+size,p),q)

# A round that counts one more, and a round that does not.
def tally(+rest: Nat, +at: Nat, +size: Nat, +small: {Z.high(63n,Nat.add(size,1n)) == False{} : Bool},
          left: Z.Below(Nat.add(at,1n+rest),2n+size)) ->
  Tally(S.safe(S.Plus{},63n,at,1n),S.sum(64n,at,1n),rest,size):
  spread(at,rest,size,small,twice(Nat.add(Nat.add(at,1n),rest),2n+size,together(at,rest,size,left)))

def idle(+rest: Nat, +at: Nat, +size: Nat, left: Z.Below(Nat.add(at,1n+rest),2n+size)) -> Z.Below(Nat.add(at,rest),2n+size):
  lower(Nat.add(at,rest),1n+size,
    %onward(at,rest) : Z.Below(_,2n+size)
    left)

# Inputs that end a chain of links: -2^31 in an i32 column and -2^63 in an
# i64 column. A proof about them keeps the number open, because the kernel
# would count up to it.
def negative(+n: Nat, high: {Z.high(63n,n) == True{} : Bool}) -> {Z.compare(n,0n) == LT{} : Cmp}:
  %Equal.sym(Bool,Z.high(63n,n),True{},high) : {Z.order(_,False{},n,0n) == LT{} : Cmp}
  {==}

def narrow(+n: Nat, high: {Z.high(31n,n) == True{} : Bool}) -> {Z.compare(L.extend(31n,32n,n),0n) == LT{} : Cmp}:
  %K.zero(n) : {_ == LT{} : Cmp}
  %Equal.sym(Bool,Z.high(31n,n),True{},high) : {Z.order(_,False{},n,0n) == LT{} : Cmp}
  {==}

def least() -> {Z.compare(Z.weight(63n),0n) == LT{} : Cmp}:
  negative(Z.weight(63n),E.min_sign(63n))

# A scalar cursor is truncated before its first signed comparison.
# Transport its sign separately to keep the large magnitude symbolic.
def low_minimum(+k: Nat) ->
  {L.low(1n+k,Z.weight(k)) == Z.weight(k) : Nat}:
  L.recover(1n+k,Z.weight(k),E.min_fit(k))

def negative_input(+n: Nat, +word: Nat, same: {word == n : Nat},
                   below: {Z.compare(n,0n) == LT{} : Cmp}) ->
  {Z.compare(word,0n) == LT{} : Cmp}:
  %Equal.sym(Nat,word,n,same) : {Z.compare(_,0n) == LT{} : Cmp}
  below

def least_input() -> {Z.compare(L.low(64n,Z.weight(63n)),0n) == LT{} : Cmp}:
  negative_input(Z.weight(63n),L.low(64n,Z.weight(63n)),low_minimum(63n),least())
def least32() -> {Z.compare(L.extend(31n,32n,Z.weight(31n)),0n) == LT{} : Cmp}:
  narrow(Z.weight(31n),E.min_sign(31n))

def unmoved(n: Nat) -> {Nat.sub(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

# A loop that counts down from a small number ends with 0 - 1.
def below_zero(+k: Nat) -> {Z.high(k,S.difference(1n+k,0n,1n)) == True{} : Bool}:
  %Equal.sym(Nat,Nat.sub(Z.mask(1n+k),0n),Z.mask(1n+k),unmoved(Z.mask(1n+k))) : {Z.high(k,_) == True{} : Bool}
  R.signed(k)

def minus_one() -> {Z.compare(S.difference(64n,0n,1n),0n) == LT{} : Cmp}:
  negative(S.difference(64n,0n,1n),below_zero(63n))

# A constant such as -2 lies below every small number.
def beneath(+x: Nat, +n: Nat, low: {Z.high(63n,x) == False{} : Bool}, high: {Z.high(63n,n) == True{} : Bool}) ->
  {Z.compare(x,n) == GT{} : Cmp}:
  %Equal.sym(Bool,Z.high(63n,x),False{},low) : {Z.order(_,Z.high(63n,n),x,n) == GT{} : Cmp}
  %Equal.sym(Bool,Z.high(63n,n),True{},high) : {Z.order(False{},_,x,n) == GT{} : Cmp}
  {==}

def beyond(+k: Nat, +n: Nat, +x: Nat, a: {Nat.add(1n+k,n) == 63n : Nat}, b: {1n+n == Nat.sub(63n,k) : Nat},
          low: {Z.high(63n,x) == False{} : Bool}) -> {Z.compare(x,L.boundary(True{},1n+k)) == GT{} : Cmp}:
  beneath(x,L.boundary(True{},1n+k),low,
    %b : {Z.high(63n,L.shift(1n+k,Z.mask(_))) == True{} : Bool}
    %a : {Z.high(_,L.shift(1n+k,Z.mask(1n+n))) == True{} : Bool}
    G.negative(1n+k,n))

# A read of a list, with the element apart from the test of its index.
def element(data: List<&2,Nat>, i: Nat) -> Nat:
  match data i:
    case Nil{} _:
      0n
    case h <> t 0n:
      h
    case h <> t 1n+j:
      element(t,j)

def fetched(data: List<&2,Nat>, i: Nat) -> {S.within(Cmp.is_lt(Nat.cmp(i,S.count(data))),S.word(element(data,i))) == S.fetch(data,i) : S.Value}:
  match data i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+j:
      {==}
    case h <> t 0n:
      {==}
    case h <> t 1n+j:
      fetched(t,j)

# The same round if the next index is an unbounded sum.
def Onward(inside: Cmp, +next: Nat, +rest: Nat, +size: Nat) -> Data:
  match inside:
    case LT{}:
      Left(rest,next,size)
    case _:
      Unit

def forward_from(inside: Cmp, +next: Nat, +rest: Nat, +size: Nat, left: Left(rest,next,size)) -> Onward(inside,next,rest,size):
  match inside:
    case LT{}: left
    case EQ{}: Unit{}
    case GT{}: Unit{}

def zero_low(m: Nat) -> {Cmp.is_le(Nat.cmp(0n,m)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k: {==}

def forward_at(+at: Nat, rest: Nat) -> Onward(Nat.cmp(at,Nat.add(at,rest)),Nat.add(at,1n),rest,Nat.add(at,rest)):
  match rest:
    case 0n:
      %Equal.sym(Cmp,Nat.cmp(at,Nat.add(at,0n)),EQ{},finished(at)) : Onward(_,Nat.add(at,1n),0n,Nat.add(at,0n))
      Unit{}
    case 1n+ +i:
      forward_from(Nat.cmp(at,Nat.add(at,1n+i)),Nat.add(at,1n),1n+i,Nat.add(at,1n+i),shift(at,i))

def forward(+rest: Nat, +at: Nat, +size: Nat, left: {Nat.add(at,rest) == size : Nat}) ->
  Onward(Nat.cmp(at,size),Nat.add(at,1n),rest,size):
  %left : Onward(Nat.cmp(at,_),Nat.add(at,1n),rest,_)
  forward_at(at,rest)

# An index below a length is at most the length after one more step.
def upto(at: Nat, size: Nat, +low: {True{} == Cmp.is_lt(Nat.cmp(at,size)) : Bool}) ->
  {True{} == Cmp.is_le(Nat.cmp(Nat.add(at,1n),size)) : Bool}:
  match at size:
    case 0n 0n: low
    case 0n 1n+ +m: Equal.sym(Bool,Cmp.is_le(Nat.cmp(0n,m)),True{},zero_low(m))
    case 1n+n 0n: low
    case 1n+n 1n+m: upto(n,m,low)

def upto_order(+at: Nat, +size: Nat, low: {LT{} == Nat.cmp(at,size) : Cmp}) ->
  {True{} == Cmp.is_le(Nat.cmp(Nat.add(at,1n),size)) : Bool}:
  upto(at,size,%low : {True{} == Cmp.is_lt(_) : Bool} {==})

# One of two opposite tests decides the other.
def straight(c: Cmp) -> {Bool.not(Cmp.is_lt(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def not_below(+c: Cmp, +b: Bool, known: {b == Cmp.is_ge(c) : Bool}) -> {Bool.not(b) == Cmp.is_lt(c) : Bool}:
  %Equal.sym(Bool,b,Cmp.is_ge(c),known) : {Bool.not(_) == Cmp.is_lt(c) : Bool}
  Z.reverse(c)

def not_from(+c: Cmp, +b: Bool, known: {b == Cmp.is_lt(c) : Bool}) -> {Bool.not(b) == Cmp.is_ge(c) : Bool}:
  %Equal.sym(Bool,b,Cmp.is_lt(c),known) : {Bool.not(_) == Cmp.is_ge(c) : Bool}
  straight(c)

def upright(c: Cmp) -> {Bool.not(Cmp.is_le(c)) == Cmp.is_gt(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def upturned(c: Cmp) -> {Bool.not(Cmp.is_gt(c)) == Cmp.is_le(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def not_above(+c: Cmp, +b: Bool, known: {b == Cmp.is_le(c) : Bool}) -> {Bool.not(b) == Cmp.is_gt(c) : Bool}:
  %Equal.sym(Bool,b,Cmp.is_le(c),known) : {Bool.not(_) == Cmp.is_gt(c) : Bool}
  upright(c)

def not_upto(+c: Cmp, +b: Bool, known: {b == Cmp.is_gt(c) : Bool}) -> {Bool.not(b) == Cmp.is_le(c) : Bool}:
  %Equal.sym(Bool,b,Cmp.is_gt(c),known) : {Bool.not(_) == Cmp.is_le(c) : Bool}
  upturned(c)

# A number compared with itself.
def level(n: Nat) -> {Nat.cmp(n,n) == EQ{} : Cmp}:
  E.same(n)
