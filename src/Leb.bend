import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Slices.bend as L

# A group carries seven bits, least significant group first. The budget
# is the number of bytes available. An empty budget produces no bytes.
def bits(groups: Nat) -> Nat:
  match groups:
    case 0n:
      0n
    case 1n+n:
      7n+bits(n)

def emit(lo: Nat, q: Nat, rest: List<&2,Nat>) -> List<&2,Nat>:
  match q:
    case 0n:
      [lo]
    case 1n+y:
      (128n+lo) <> rest

def encode(groups: Nat, +x: Nat) -> List<&2,Nat>:
  match groups:
    case 0n:
      Nil{}
    case 1n+n:
      +q = B.high(7n,x)
      emit(B.low(7n,x),q,encode(n,q))

# The reader accepts a single canonical integer, with no trailing bytes.
# Check the continuation flag, the byte range and the absence of a
# redundant most significant zero group independently of the writer.
def last(byte: Nat, rest: List<&2,Nat>) -> Maybe<&2,Nat>:
  match rest:
    case Nil{}:
      Some{byte}
    case _ <> _:
      None{}

def join(+lo: Nat, more: Maybe<&2,Nat>) -> Maybe<&2,Nat>:
  match more:
    case Some{1n+y}:
      Bool.pick(Maybe<&2,Nat>, Nat.is_lt(lo,128n), Some{B.join(7n,lo,1n+y)}, None{})
    case _:
      None{}

def decode(xs: List<&2,Nat>) -> Maybe<&2,Nat>:
  match xs:
    case Nil{}:
      None{}
    case x <> tail:
      +x = x
      +tail = tail
      Bool.pick(Maybe<&2,Nat>, Nat.is_lt(x,128n), last(x,tail),
        join(Nat.sub(x,128n),decode(tail)))

# Dividing a word of width n+k by 2^n leaves at most k bits.
def quotient(n: Nat, +k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(Nat.add(n,k)))) ->
  Z.Below(B.high(n,x),Z.weight(k)):
  match n:
    case 0n:
      fit
    case 1n+i:
      +i = i
      quotient(i,k,B.half(x),B.halves(x,Z.weight(Nat.add(i,k)),fit))

law reconstruct:
  for +n: Nat
  for +x: Nat
  {B.join(n,B.low(n,x),B.high(n,x)) == x : Nat}

def reconstruct(n,x):
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +lo = B.low(i,B.half(x))
      +hi = B.shift(i,B.high(i,B.half(x)))
      %B.low_step(i,x) : {Nat.add(_,Z.twice(hi)) == x : Nat}
      %B.unwind(x) : {Nat.add(B.push(B.odd(x),lo),Z.twice(hi)) == _ : Nat}
      %reconstruct(i,B.half(x)) :
        {Nat.add(B.push(B.odd(x),lo),Z.twice(hi)) == B.push(B.odd(x),_) : Nat}
      B.push_add(B.odd(x),lo,hi)

def unmark(lo: Nat) -> {Nat.sub(128n+lo,128n) == lo : Nat}:
  L.cancel(128n,lo)

def marked(lo: Nat) -> {Nat.is_lt(128n+lo,128n) == False{} : Bool}:
  match lo:
    case 0n:
      {==}
    case 1n+i:
      {==}

def Fits(n: Nat, x: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+i:
      Z.Below(x,Z.weight(7n+bits(i)))

def remaining(n: Nat, y: Nat, fit: Z.Below(1n+y,Z.weight(bits(n)))) -> Fits(n,1n+y):
  match n:
    case 0n:
      Empty.absurd(Empty,B.impossible(y,fit))
    case 1n+i:
      fit

def small_digit(+lo: Nat, p: {Nat.is_lt(lo,128n) == True{} : Bool} & Z.Below(lo,128n)) ->
  {Nat.is_lt(lo,128n) == True{} : Bool}:
  (lt,_) = p
  lt

def read_group(+n: Nat, +lo: Nat, +q: Nat, small: Z.Below(lo,128n),
  fit: Z.Below(q,Z.weight(bits(n))),
  f: Fits(n,q) -> {decode(encode(n,q)) == Some{q} : Maybe<&2,Nat>}) ->
  {decode(emit(lo,q,encode(n,q))) == Some{B.join(7n,lo,q)} : Maybe<&2,Nat>}:
  match q:
    case 0n:
      lt = small_digit(lo,L.in_range(lo,128n,small))
      %Equal.sym(Nat,Nat.add(lo,0n),lo,A.right_zero(lo)) : {decode([lo]) == Some{_} : Maybe<&2,Nat>}
      %lt : {decode([lo]) == Bool.pick(Maybe<&2,Nat>,_,Some{lo},join(Nat.sub(lo,128n),None{})) : Maybe<&2,Nat>}
      {==}
    case 1n+y:
      +y = y
      +rest = encode(n,1n+y)
      +lhs = decode((128n+lo) <> rest)
      +rhs : Maybe<&2,Nat> = Some{B.join(7n,lo,1n+y)}
      lt = small_digit(lo,L.in_range(lo,128n,small))
      %lt : {lhs == Bool.pick(Maybe<&2,Nat>,_,rhs,None{}) : Maybe<&2,Nat>}
      %f(remaining(n,y,fit)) : {lhs == join(lo,_) : Maybe<&2,Nat>}
      %unmark(lo) : {lhs == join(_,decode(rest)) : Maybe<&2,Nat>}
      %marked(lo) :
        {lhs == Bool.pick(Maybe<&2,Nat>,_,last(128n+lo,rest),join(Nat.sub(128n+lo,128n),decode(rest))) : Maybe<&2,Nat>}
      {==}

law roundtrip:
  for +n: Nat
  for +x: Nat
  for fit: Fits(n,x)
  {decode(encode(n,x)) == Some{x} : Maybe<&2,Nat>}

def roundtrip(n,x,fit):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      %reconstruct(7n,x) : {decode(encode(1n+i,x)) == Some{_} : Maybe<&2,Nat>}
      read_group(i,B.low(7n,x),q,B.low_fits(7n,x),quotient(7n,bits(i),x,fit),
        p => roundtrip(i,q,p))

# Two or more bytes are necessary exactly when the number will not
# fit in seven bits per byte with one fewer byte. Zero needs one byte.
def Shortest(bytes: Nat, x: Nat) -> Type:
  match bytes:
    case 0n:
      Empty
    case 1n:
      Unit
    case 2n+n:
      Z.Below(x,Z.weight(bits(1n+n))) -> Empty

def essential(+k: Nat, +x: Nat, +y: Nat,
             eq: {B.high(7n,x) == 1n+y : Nat},
             need: Z.Below(1n+y,Z.weight(bits(k))) -> Empty,
             small: Z.Below(x,Z.weight(bits(1n+k)))) -> Empty:
  need(
    %eq : Z.Below(_,Z.weight(bits(k)))
    quotient(7n,bits(k),x,small))

def positive(y: Nat, fit: Z.Below(1n+y,1n)) -> Empty:
  B.impossible(y,fit)

def one_more(+bytes: Nat, +x: Nat, +y: Nat,
             eq: {B.high(7n,x) == 1n+y : Nat}, need: Shortest(bytes,1n+y)) ->
  Shortest(1n+bytes,x):
  match bytes:
    case 0n:
      match need:
    case 1n:
      small => essential(0n,x,y,eq,p => positive(y,p),small)
    case 2n+k:
      small => essential(1n+k,x,y,eq,need,small)

def require_group(+n: Nat, +x: Nat, +q: Nat, eq: {B.high(7n,x) == q : Nat},
  fit: Z.Below(q,Z.weight(bits(n))), f: Fits(n,q) -> Shortest(S.count(encode(n,q)),q)) ->
  Shortest(S.count(emit(B.low(7n,x),q,encode(n,q))),x):
  match q:
    case 0n:
      Unit{}
    case 1n+y:
      +y = y
      one_more(S.count(encode(n,1n+y)),x,y,eq,f(remaining(n,y,fit)))

law minimal:
  for +n: Nat
  for +x: Nat
  for fit: Fits(n,x)
  Shortest(S.count(encode(n,x)),x)

def minimal(n,x,fit):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      require_group(i,x,q,{==},quotient(7n,bits(i),x,fit),p => minimal(i,q,p))

def space(+n: Nat, lo: Nat, q: Nat, +rest: List<&2,Nat>, ok: Z.Below(S.count(rest),1n+n)) ->
  Z.Below(S.count(emit(lo,q,rest)),2n+n):
  match q:
    case 0n:
      Unit{}
    case 1n+y:
      ok

def size(+n: Nat, +x: Nat) -> Z.Below(S.count(encode(n,x)),1n+n):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      space(i,B.low(7n,x),q,encode(i,q),size(i,q))

def sufficient(+width: Nat, +extra: Nat, +groups: Nat, +x: Nat,
               eq: {Nat.add(width,extra) == 7n+bits(groups) : Nat}) ->
  Fits(1n+groups,B.low(width,x)):
  %eq : Z.Below(B.low(width,x),Z.weight(_))
  %A.limit(width,extra) : Z.Below(B.low(width,x),_)
  A.room(B.low(width,x),Z.weight(width),B.shift(width,Z.mask(extra)),B.low_fits(width,x))

# Ten bytes cover every bit pattern of an i64, including values
# whose signed interpretation is negative.
def word(+x: Nat) -> Fits(10n,B.low(64n,x)):
  sufficient(64n,6n,9n,x,{==})
