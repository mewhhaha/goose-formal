import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Leb.bend as D
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Slices.bend as L

# A flag just above the payload sets exactly one additional bit.
# The same proof applies to the u8 loop and the i64 fast path.
def combine(+width: Nat, a: Nat, b: Nat) -> Nat:
  B.value(B.union(B.digits(width,a),B.digits(width,b)))

def zero(n: Nat) -> {combine(n,0n,0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %zero(i) : {Z.twice(combine(i,0n,0n)) == Z.twice(_) : Nat}
      {==}

def unaltered(b: Bool) -> {Bool.or(b,False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def lift(+n: Nat, +x: Nat, +z: Nat) ->
  {combine(1n+n,x,Z.twice(z)) == B.push(B.odd(x),combine(n,B.half(x),z)) : Nat}:
  +tail = B.union(B.digits(n,B.half(x)),B.digits(n,B.half(Z.twice(z))))
  +lhs = combine(1n+n,x,Z.twice(z))
  %B.halve(z) : {lhs == B.push(B.odd(x),combine(n,B.half(x),_)) : Nat}
  %B.prepend(B.odd(x),tail) : {lhs == _ : Nat}
  %unaltered(B.odd(x)) : {lhs == B.value(_ <> tail) : Nat}
  %B.even(z) : {lhs == B.value(Bool.or(B.odd(x),_) <> tail) : Nat}
  {==}

law disjoint:
  for +n: Nat
  for +more: Nat
  for +x: Nat
  for small: Z.Below(x,Z.weight(n))
  {combine(Nat.add(n,1n+more),x,Z.weight(n)) == Nat.add(x,Z.weight(n)) : Nat}

def disjoint(n,more,x,small):
  match n x:
    case 0n 0n:
      %zero(more) : {combine(1n+more,0n,1n) == 1n+Z.twice(_) : Nat}
      {==}
    case 0n 1n+y:
      Empty.absurd({combine(1n+more,1n+y,1n) == Nat.add(1n+y,1n) : Nat},B.impossible(y,small))
    case 1n+i y:
      +y = y
      +i = i
      +w = Nat.add(i,1n+more)
      +lo = B.half(y)
      +hi = Z.weight(i)
      +lhs = combine(1n+w,y,Z.twice(hi))
      %B.unwind(y) : {lhs == Nat.add(_,Z.twice(hi)) : Nat}
      %Equal.sym(Nat,Nat.add(B.push(B.odd(y),lo),Z.twice(hi)),B.push(B.odd(y),Nat.add(lo,hi)),
        B.push_add(B.odd(y),lo,hi)) : {lhs == _ : Nat}
      %disjoint(i,more,lo,B.halves(y,hi,small)) : {lhs == B.push(B.odd(y),_) : Nat}
      lift(w,y,hi)

def tag(+more: Nat, +x: Nat, fit: Z.Below(x,128n)) ->
  {combine(8n+more,x,128n) == 128n+x : Nat}:
  %A.swap(x,128n) : {combine(8n+more,x,128n) == _ : Nat}
  disjoint(7n,more,x,fit)

def division(x: Nat) -> {B.half(x) == Nat.div(x,2n) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+y:
      +y = y
      %Equal.sym(Nat,Nat.div(2n+y,2n),1n+Nat.div(y,2n),Z.bump(y,0n)) :
        {B.half(2n+y) == _ : Nat}
      %division(y) : {B.half(2n+y) == 1n+_ : Nat}
      {==}

def dropped(n: Nat) -> {B.high(n,0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      dropped(j)

law large:
  for +n: Nat
  for +x: Nat
  {Z.high(n,x) == Nat.is_ne(B.high(n,x),0n) : Bool}

def large(n,x):
  match n x:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+j 0n:
      %Equal.sym(Nat,B.high(j,0n),0n,dropped(j)) : {False{} == Nat.is_ne(_,0n) : Bool}
      {==}
    case 1n+j 1n+y:
      +j = j
      +x : Nat = 1n+y
      %division(x) : {Z.high(j,_) == Nat.is_ne(B.high(1n+j,x),0n) : Bool}
      large(j,B.half(x))

def same(x: Nat) -> {Bool.not(Nat.is_ne(x,0n)) == Nat.is_eq(x,0n) : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

def below(+n: Nat, +x: Nat) ->
  {Bool.not(Z.high(n,x)) == Nat.is_eq(B.high(n,x),0n) : Bool}:
  %same(B.high(n,x)) : {Bool.not(Z.high(n,x)) == _ : Bool}
  %large(n,x) : {Bool.not(Z.high(n,x)) == Bool.not(_) : Bool}
  {==}

def small(+n: Nat, +x: Nat) ->
  {Nat.is_lt(x,Z.weight(n)) == Nat.is_eq(B.high(n,x),0n) : Bool}:
  %Z.within(n,x) : {_ == Nat.is_eq(B.high(n,x),0n) : Bool}
  below(n,x)

def last(+x: Nat, stop: {B.high(7n,x) == 0n : Nat}) ->
  {B.low(7n,x) == x : Nat}:
  %A.right_zero(B.low(7n,x)) : {_ == x : Nat}
  %stop : {B.join(7n,B.low(7n,x),_) == x : Nat}
  D.reconstruct(7n,x)

def positive(+x: Nat, stop: {B.high(14n,x) == 0n : Nat}) ->
  {Z.high(63n,x) == False{} : Bool}:
  %stop : {Z.high(63n,x) == Nat.is_ne(B.high(49n,_),0n) : Bool}
  large(63n,x)

def shifted(+x: Nat, stop: {B.high(14n,x) == 0n : Nat}) ->
  {S.signed_shift(x,7n) == B.high(7n,x) : Nat}:
  %positive(x,stop) : {S.signed_shift(x,7n) == B.fill(_,57n,7n,B.high(7n,x)) : Nat}
  {==}

def low8(+x: Nat) -> Z.Below(B.low(7n,x),256n):
  A.room(B.low(7n,x),128n,128n,B.low_fits(7n,x))

def high8(+x: Nat) -> Z.Below(128n+B.low(7n,x),256n):
  A.offset_below(128n,B.low(7n,x),128n,B.low_fits(7n,x))

def set(+x: Nat) ->
  {combine(64n,B.masked(64n,x,127n),128n) == 128n+B.low(7n,x) : Nat}:
  %M.low_mask(7n,57n,x) :
    {combine(64n,B.masked(64n,x,127n),128n) == 128n+_ : Nat}
  tag(56n,B.masked(64n,x,127n),
    %Equal.sym(Nat,B.masked(64n,x,127n),B.low(7n,x),M.low_mask(7n,57n,x)) : Z.Below(_,128n)
    B.low_fits(7n,x))

def cast(+x: Nat, ok: Z.Below(x,256n)) ->
  {S.checked_narrow(S.Word{8n},S.Word{x}) == S.word(x) : S.Value}:
  M.cast(8n,x,L.in_range(x,256n,ok))

def final_cast(+x: Nat, stop: {B.high(7n,x) == 0n : Nat}) ->
  {S.checked_narrow(S.Word{8n},S.Word{x}) == S.word(B.low(7n,x)) : S.Value}:
  %last(x,stop) : {S.checked_narrow(S.Word{8n},S.Word{_}) == S.word(B.low(7n,x)) : S.Value}
  cast(B.low(7n,x),low8(x))

def continuation(+x: Nat) ->
  {S.checked_narrow(S.Word{8n},S.Word{B.word_or(64n,B.masked(64n,x,127n),128n)}) ==
   S.word(128n+B.low(7n,x)) : S.Value}:
  +full = combine(64n,B.masked(64n,x,127n),128n)
  %Equal.sym(Nat,B.word_or(64n,B.masked(64n,x,127n),128n),full,B.word_or_bits(64n,B.masked(64n,x,127n),128n)) :
    {S.checked_narrow(S.Word{8n},S.Word{_}) == S.word(128n+B.low(7n,x)) : S.Value}
  %Equal.sym(Nat,full,128n+B.low(7n,x),set(x)) :
    {S.checked_narrow(S.Word{8n},S.Word{_}) == S.word(128n+B.low(7n,x)) : S.Value}
  cast(128n+B.low(7n,x),high8(x))

def digit(+x: Nat) ->
  {S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,x,127n)}) ==
    S.word(B.low(7n,x)) : S.Value}:
  %Equal.sym(Nat,B.masked(64n,x,127n),B.low(7n,x),M.low_mask(7n,57n,x)) :
    {S.checked_narrow(S.Word{8n},S.Word{_}) == S.word(B.low(7n,x)) : S.Value}
  cast(B.low(7n,x),low8(x))
