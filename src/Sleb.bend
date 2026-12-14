import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Leb.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Slices.bend as L

# A signed group reserves its last bit for the sign. Thus a single
# byte can represent a magnitude of zero through 63 for either sign.
type Number is Data:
  Signed{negative: Bool, magnitude: Nat}

def Fits(n: Nat, x: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+i:
      Z.Below(x,Z.weight(6n+D.bits(i)))

def encode(n: Nat, +s: Bool, +x: Nat) -> List<&2,Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+i:
      D.emit(C.word(7n,s,x),B.high(6n,x),encode(i,s,B.high(7n,x)))

def number(+x: Nat) -> Number:
  +s = B.test(63n,x)
  Signed{s,C.word(64n,s,x)}

def bytes(+x: Nat) -> List<&2,Nat>:
  +s = B.test(63n,x)
  encode(10n,s,C.word(64n,s,x))

def bits(v: Number) -> Nat:
  match v:
    case Signed{s,x}:
      C.word(64n,s,x)

def pattern(+x: Nat) -> {bits(number(x)) == B.low(64n,x) : Nat}:
  C.inverse(64n,B.test(63n,x),x)

# Unsigned remainders can be zero in a valid multibyte signed
# encoding. Reject a redundant group exactly when the reconstructed
# signed value fits in the preceding six magnitude bits.
def last(+byte: Nat, rest: List<&2,Nat>) -> Maybe<&2,Number>:
  match rest:
    case Nil{}:
      +s = Z.high(6n,byte)
      Some{Signed{s,C.word(7n,s,byte)}}
    case _ <> _:
      None{}

def needed(s: Bool, +x: Nat) -> Maybe<&2,Number>:
  Bool.pick(Maybe<&2,Number>,Nat.is_ne(B.high(6n,x),0n),Some{Signed{s,x}},None{})

def join(+lo: Nat, tail: Maybe<&2,Number>) -> Maybe<&2,Number>:
  match tail:
    case Some{Signed{+s,x}}:
      Bool.pick(Maybe<&2,Number>,Nat.is_lt(lo,128n),needed(s,B.join(7n,C.word(7n,s,lo),x)),None{})
    case None{}:
      None{}

def decode(xs: List<&2,Nat>) -> Maybe<&2,Number>:
  match xs:
    case Nil{}:
      None{}
    case +byte <> +tail:
      Bool.pick(Maybe<&2,Number>,Nat.is_lt(byte,128n),last(byte,tail),
        join(Nat.sub(byte,128n),decode(tail)))

def digit(+s: Bool, +x: Nat) -> {Nat.is_lt(C.word(7n,s,x),128n) == True{} : Bool}:
  D.small_digit(C.word(7n,s,x),L.in_range(C.word(7n,s,x),128n,C.fits(7n,s,x)))

def final(+s: Bool, +x: Nat, p: {B.high(6n,x) == 0n : Nat} & {B.high(6n,x) == 0n : Nat}) ->
  {decode([C.word(7n,s,x)]) == Some{Signed{s,x}} : Maybe<&2,Number>}:
  (p1,p2) = p
  +lo = C.word(7n,s,x)
  +rhs : Maybe<&2,Number> = Some{Signed{s,x}}
  %Equal.sym(Bool,Nat.is_lt(lo,128n),True{},digit(s,x)) :
    {Bool.pick(Maybe<&2,Number>,_,last(lo,Nil{}),join(Nat.sub(lo,128n),None{})) == rhs : Maybe<&2,Number>}
  %Equal.sym(Bool,Z.high(6n,lo),s,C.sign(6n,s,x,C.small(6n,x,p1))) :
    {Some{Signed{_,C.word(7n,_,lo)}} == rhs : Maybe<&2,Number>}
  %B.recover(7n,x,C.grow(6n,x,C.small(6n,x,p2))) :
    {Some{Signed{s,C.word(7n,s,lo)}} == Some{Signed{s,_}} : Maybe<&2,Number>}
  %C.inverse(7n,s,x) :
    {Some{Signed{s,C.word(7n,s,lo)}} == Some{Signed{s,_}} : Maybe<&2,Number>}
  {==}

# Transport the bit count before applying the power of two. This avoids
# reducing the unary weight of the two leading groups during conversion.
def consume(+outer: Nat, +inner: Nat, +x: Nat,
            size: {Nat.add(7n,6n+D.bits(inner)) == 6n+D.bits(outer) : Nat},
            fit: Fits(1n+outer,x)) ->
  Fits(1n+inner,B.high(7n,x)):
  +tail : Nat = 6n+D.bits(inner)
  D.quotient(7n,tail,x,
    %Equal.sym(Nat,Nat.add(7n,tail),6n+D.bits(outer),size) : Z.Below(x,Z.weight(_))
    fit)

def remaining(n: Nat, +x: Nat, +y: Nat,
              eq: {B.high(6n,x) == 1n+y : Nat}, fit: Fits(1n+n,x)) ->
  Fits(n,B.high(7n,x)):
  match n:
    case 0n:
      D.positive(y,%eq : Z.Below(_,1n) D.quotient(6n,0n,x,fit))
    case 1n+i:
      +i = i
      consume(1n+i,i,x,{==},fit)

def recover(+s: Bool, +x: Nat, +y: Nat, eq: {B.high(6n,x) == 1n+y : Nat}) ->
  {join(C.word(7n,s,x),Some{Signed{s,B.high(7n,x)}}) == Some{Signed{s,x}} : Maybe<&2,Number>}:
  +lo = C.word(7n,s,x)
  +hi = B.high(7n,x)
  +v = B.join(7n,C.word(7n,s,lo),hi)
  +rhs : Maybe<&2,Number> = Some{Signed{s,x}}
  %Equal.sym(Bool,Nat.is_lt(lo,128n),True{},digit(s,x)) :
    {Bool.pick(Maybe<&2,Number>,_,needed(s,v),None{}) == rhs : Maybe<&2,Number>}
  %Equal.sym(Nat,C.word(7n,s,lo),B.low(7n,x),C.inverse(7n,s,x)) :
    {needed(s,B.join(7n,_,hi)) == rhs : Maybe<&2,Number>}
  %Equal.sym(Nat,B.join(7n,B.low(7n,x),hi),x,D.reconstruct(7n,x)) :
    {needed(s,_) == rhs : Maybe<&2,Number>}
  %Equal.sym(Nat,B.high(6n,x),1n+y,eq) :
    {Bool.pick(Maybe<&2,Number>,Nat.is_ne(_,0n),rhs,None{}) == rhs : Maybe<&2,Number>}
  {==}

def more(+s: Bool, +x: Nat, +y: Nat, +rest: List<&2,Nat>, eq: {B.high(6n,x) == 1n+y : Nat},
         ih: {decode(rest) == Some{Signed{s,B.high(7n,x)}} : Maybe<&2,Number>}) ->
  {decode((128n+C.word(7n,s,x)) <> rest) == Some{Signed{s,x}} : Maybe<&2,Number>}:
  +lo = C.word(7n,s,x)
  +lhs = decode((128n+lo) <> rest)
  %recover(s,x,y,eq) : {lhs == _ : Maybe<&2,Number>}
  %ih : {lhs == join(lo,_) : Maybe<&2,Number>}
  %D.unmark(lo) : {lhs == join(_,decode(rest)) : Maybe<&2,Number>}
  %D.marked(lo) :
    {lhs == Bool.pick(Maybe<&2,Number>,_,last(128n+lo,rest),join(Nat.sub(128n+lo,128n),decode(rest))) : Maybe<&2,Number>}
  {==}

def read_group(+n: Nat, +s: Bool, +x: Nat, +q: Nat, eq: {B.high(6n,x) == q : Nat} & {B.high(6n,x) == q : Nat},
               fit: Fits(1n+n,x), f: Fits(n,B.high(7n,x)) ->
                 {decode(encode(n,s,B.high(7n,x))) == Some{Signed{s,B.high(7n,x)}} : Maybe<&2,Number>}) ->
  {decode(D.emit(C.word(7n,s,x),q,encode(n,s,B.high(7n,x)))) == Some{Signed{s,x}} : Maybe<&2,Number>}:
  match q:
    case 0n:
      final(s,x,eq)
    case 1n+y:
      (p,r) = eq
      +y = y
      more(s,x,y,encode(n,s,B.high(7n,x)),p,f(remaining(n,x,y,r,fit)))

law roundtrip:
  for +n: Nat
  for +s: Bool
  for +x: Nat
  for fit: Fits(n,x)
  {decode(encode(n,s,x)) == Some{Signed{s,x}} : Maybe<&2,Number>}

def roundtrip(n,s,x,fit):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      read_group(i,s,x,B.high(6n,x),({==},{==}),fit,p => roundtrip(i,s,B.high(7n,x),p))

# With one fewer byte a nonempty signed encoding has only 7k-1
# magnitude bits. The proof covers both redundant 0 and -1 groups.
def Shortest(bytes: Nat, x: Nat) -> Type:
  match bytes:
    case 0n:
      Empty
    case 1n:
      Unit
    case 2n+i:
      Fits(1n+i,x) -> Empty

def impossible(y: Nat, eq: {1n+y == 0n : Nat}) -> Empty:
  D.positive(y,
    %Equal.sym(Nat,1n+y,0n,eq) : Z.Below(_,1n)
    Unit{})

def one_more(+bytes: Nat, +x: Nat, +y: Nat,
             eq: {B.high(6n,x) == 1n+y : Nat}, need: Shortest(bytes,B.high(7n,x))) ->
  Shortest(1n+bytes,x):
  match bytes:
    case 0n:
      match need:
    case 1n:
      small => impossible(y,%eq : {_ == 0n : Nat} C.zero(6n,x,small))
    case 2n+i:
      +i = i
      small => need(consume(1n+i,i,x,{==},small))

def require_group(+n: Nat, +s: Bool, +x: Nat, +q: Nat, eq: {B.high(6n,x) == q : Nat} & {B.high(6n,x) == q : Nat},
                  fit: Fits(1n+n,x), f: Fits(n,B.high(7n,x)) ->
                    Shortest(S.count(encode(n,s,B.high(7n,x))),B.high(7n,x))) ->
  Shortest(S.count(D.emit(C.word(7n,s,x),q,encode(n,s,B.high(7n,x)))),x):
  match q:
    case 0n:
      Unit{}
    case 1n+y:
      (p,r) = eq
      +y = y
      one_more(S.count(encode(n,s,B.high(7n,x))),x,y,p,f(remaining(n,x,y,r,fit)))

law minimal:
  for +n: Nat
  for +s: Bool
  for +x: Nat
  for fit: Fits(n,x)
  Shortest(S.count(encode(n,s,x)),x)

def minimal(n,s,x,fit):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      require_group(i,s,x,B.high(6n,x),({==},{==}),fit,p => minimal(i,s,B.high(7n,x),p))

def size(+n: Nat, +s: Bool, +x: Nat) -> Z.Below(S.count(encode(n,s,x)),1n+n):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      D.space(i,C.word(7n,s,x),B.high(6n,x),encode(i,s,q),size(i,s,q))

def sufficient(+width: Nat, +extra: Nat, +groups: Nat, +x: Nat,
               eq: {Nat.add(width,extra) == 6n+D.bits(groups) : Nat}, fit: Z.Below(x,Z.weight(width))) ->
  Fits(1n+groups,x):
  %eq : Z.Below(x,Z.weight(_))
  A.filled(False{},width,extra,x,fit)

def capacity(+x: Nat) -> Fits(10n,C.word(64n,B.test(63n,x),x)):
  sufficient(63n,6n,9n,C.word(64n,B.test(63n,x),x),{==},C.magnitude(63n,x))

law word:
  for +x: Nat
  {decode(bytes(x)) == Some{number(x)} : Maybe<&2,Number>}

def word(x):
  +x = x
  +s = B.test(63n,x)
  roundtrip(10n,s,C.word(64n,s,x),capacity(x))

# Interpret a decoded signed number as a 64-bit bit pattern. No
# conversion through a host integer is needed at either endpoint.
def convert(v: Maybe<&2,Number>) -> Maybe<&2,Nat>:
  match v:
    case None{}:
      None{}
    case Some{n}:
      Some{bits(n)}

def read64(xs: List<&2,Nat>) -> Maybe<&2,Nat>:
  convert(decode(xs))

law read_back:
  for +x: Nat
  {read64(bytes(x)) == Some{B.low(64n,x)} : Maybe<&2,Nat>}

def read_back(x):
  +x = x
  %pattern(x) : {read64(bytes(x)) == Some{_} : Maybe<&2,Nat>}
  %word(x) : {read64(bytes(x)) == convert(_) : Maybe<&2,Nat>}
  {==}
