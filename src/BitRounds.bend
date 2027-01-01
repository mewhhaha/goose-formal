import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./FloatFold.bend as F
import ./BitProduct.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

def rounds(+w: Nat,n: Nat,+x: Nat,+y: Nat,+r: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+j:
      S.choose(S.bit(Nat.is_ne(y,0n)),
        rounds(w,j,B.low(w,Z.twice(x)),B.half(y),P.moved(w,B.odd(y),x,r)),S.word(r))

def run(n: Nat,x: Nat,y: Nat,r: Nat) -> S.Value:
  rounds(64n,n,x,y,r)

def sum_fits(+w: Nat,+r: Nat,+x: Nat) -> Z.Below(S.sum(w,r,x),Z.weight(w)):
  %Equal.sym(Nat,S.sum(w,r,x),Nat.mod(Nat.add(r,x),Z.weight(w)),D.addition(w,r,x)) :
    Z.Below(_,Z.weight(w))
  R.fits(Z.mask(w),Nat.add(r,x))

def stays(+w: Nat,b: Bool,+r: Nat,+x: Nat,fit: Z.Below(r,Z.weight(w))) ->
  Z.Below(P.moved(w,b,x,r),Z.weight(w)):
  match b:
    case False{}: fit
    case True{}: sum_fits(w,r,x)

def select(+w: Nat,+x: Nat,+y: Nat,+r: Nat,+later: S.Value,fit: Z.Below(r,Z.weight(w)),
           same: {later == S.word(P.value(w,r,x,y)) : S.Value}) ->
  {S.choose(S.bit(Nat.is_ne(y,0n)),later,S.word(r)) == S.word(P.value(w,r,x,y)) : S.Value}:
  match y:
    case 0n:
      %P.zero(w,x,r,fit) : {S.word(r) == S.word(_) : S.Value}
      {==}
    case 1n+k: same

def last(+w: Nat,+x: Nat,+y: Nat,+r: Nat,fit: Z.Below(r,Z.weight(w)),bound: Z.Below(y,1n)) ->
  {rounds(w,1n,x,y,r) == S.word(P.value(w,r,x,y)) : S.Value}:
  match y:
    case 0n:
      %P.zero(w,x,r,fit) : {S.word(r) == S.word(_) : S.Value}
      {==}
    case 1n+ +k:
      Empty.absurd({rounds(w,1n,x,1n+k,r) == S.word(P.value(w,r,x,1n+k)) : S.Value},B.impossible(k,bound))

# At most one iteration for each input bit, followed by one guard.
def enough(+w: Nat,k: Nat,+x: Nat,+y: Nat,+r: Nat,
           fit: Z.Below(r,Z.weight(w)) & Z.Below(r,Z.weight(w)),bound: Z.Below(y,Z.weight(k))) ->
  {rounds(w,1n+k,x,y,r) == S.word(P.value(w,r,x,y)) : S.Value}:
  match k:
    case 0n:
      (a,_) = fit
      last(w,x,y,r,a,bound)
    case 1n+ +j:
      (a,b) = fit
      +next = P.moved(w,B.odd(y),x,r)
      +d = B.low(w,Z.twice(x))
      +t = B.half(y)
      select(w,x,y,r,rounds(w,1n+j,d,t,next),a,
        %P.step(w,x,y,r) : {rounds(w,1n+j,d,t,next) == S.word(_) : S.Value}
        enough(w,j,d,t,next,F.repeat(next,Z.weight(w),stays(w,B.odd(y),r,x,b)),B.halves(y,Z.weight(j),bound)))

def wrapped(+w: Nat,+x: Nat,+y: Nat) ->
  {rounds(w,1n+w,B.low(w,x),B.low(w,y),0n) ==
   S.word(S.multiply(w,B.low(w,x),B.low(w,y))) : S.Value}:
  +a = B.low(w,x)
  +b = B.low(w,y)
  %P.initial(w,a,b) : {rounds(w,1n+w,a,b,0n) == S.word(_) : S.Value}
  enough(w,w,a,b,0n,(Unit{},Unit{}),B.low_fits(w,y))

def digit(b: Bool) -> {Nat.is_ne(B.push(b,0n),0n) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def tested(+y: Nat) ->
  {Nat.is_ne(B.masked(64n,y,1n),0n) == B.odd(y) : Bool}:
  digit(B.odd(y))

# Leave the count and operand width independent when comparing a
# symbolic loop head with the shift-and-add specification.
def choose(+b: Bool,+x: Nat,+yes: S.Value,+no: S.Value,
           same: {yes == no : S.Value}) ->
  {S.choose(S.bit(b),yes,S.word(x)) == S.choose(S.bit(b),no,S.word(x)) : S.Value}:
  %same : {S.choose(S.bit(b),yes,S.word(x)) == S.choose(S.bit(b),_,S.word(x)) : S.Value}
  {==}

def branch(b: Bool,+n: Nat,+x: Nat,+y: Nat,+r: Nat,+yes: S.Value,+no: S.Value,
           set: {yes == run(n,S.bits64(Z.twice(x)),B.half(y),S.sum(64n,r,x)) : S.Value},
           clear: {no == run(n,S.bits64(Z.twice(x)),B.half(y),r) : S.Value}) ->
  {S.choose(S.bit(b),yes,no) ==
   run(n,S.bits64(Z.twice(x)),B.half(y),P.moved(64n,b,x,r)) : S.Value}:
  match b:
    case True{}: set
    case False{}: clear

def next(+n: Nat,+x: Nat,+y: Nat,+r: Nat,+yes: S.Value,+no: S.Value,
           set: {yes == run(n,S.bits64(Z.twice(x)),B.half(y),S.sum(64n,r,x)) : S.Value},
           clear: {no == run(n,S.bits64(Z.twice(x)),B.half(y),r) : S.Value}) ->
  {S.choose(S.bit(Nat.is_ne(y,0n)),
     S.choose(S.bit(Nat.is_ne(B.masked(64n,y,1n),0n)),yes,no),S.word(r)) ==
   run(1n+n,x,y,r) : S.Value}:
  +later = run(n,S.bits64(Z.twice(x)),B.half(y),P.moved(64n,B.odd(y),x,r))
  +test = Nat.is_ne(B.masked(64n,y,1n),0n)
  choose(Nat.is_ne(y,0n),r,S.choose(S.bit(test),yes,no),later,
    %Equal.sym(Bool,test,B.odd(y),tested(y)) : {S.choose(S.bit(_),yes,no) == later : S.Value}
    branch(B.odd(y),n,x,y,r,yes,no,set,clear))
