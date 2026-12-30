import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Slices.bend as L

# Above the common least significant one, negation flips every bit.
def flip(xs: List<&2,Bool>) -> List<&2,Bool>:
  match xs:
    case Nil{}: Nil{}
    case b <> ys: Bool.not(b) <> flip(ys)

def tails(+xs: List<&2,Bool>) ->
  {Nat.add(B.value(xs),B.value(flip(xs))) == Z.mask(B.width(xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case False{} <> ys:
      %tails(ys) : {Nat.add(Z.twice(B.value(ys)),1n+Z.twice(B.value(flip(ys)))) == 1n+Z.twice(_) : Nat}
      C.pair(True{},B.value(ys),B.value(flip(ys)))
    case True{} <> ys:
      %tails(ys) : {Nat.add(1n+Z.twice(B.value(ys)),Z.twice(B.value(flip(ys)))) == 1n+Z.twice(_) : Nat}
      C.pair(False{},B.value(ys),B.value(flip(ys)))

def odd(+xs: List<&2,Bool>) ->
  {Nat.add(B.value(True{} <> xs),B.value(True{} <> flip(xs))) == Z.weight(1n+B.width(xs)) : Nat}:
  %tails(xs) : {Nat.add(1n+Z.twice(B.value(xs)),1n+Z.twice(B.value(flip(xs)))) == 2n+Z.twice(_) : Nat}
  %Equal.sym(Nat,Z.twice(Nat.add(B.value(xs),B.value(flip(xs)))),Nat.add(Z.twice(B.value(xs)),Z.twice(B.value(flip(xs)))),B.twice_add(B.value(xs),B.value(flip(xs)))) :
    {Nat.add(1n+Z.twice(B.value(xs)),1n+Z.twice(B.value(flip(xs)))) == 2n+_ : Nat}
  %A.right_succ(Z.twice(B.value(xs)),Z.twice(B.value(flip(xs)))) : {1n+Nat.add(Z.twice(B.value(xs)),1n+Z.twice(B.value(flip(xs)))) == 1n+_ : Nat}
  {==}

def scale(+k: Nat,+xs: List<&2,Bool>) ->
  {Nat.add(B.value(B.zeros(k,True{} <> xs)),B.value(B.zeros(k,True{} <> flip(xs)))) ==
   Z.weight(Nat.add(k,1n+B.width(xs))) : Nat}:
  +p : List<&2,Bool> = True{} <> xs
  +q : List<&2,Bool> = True{} <> flip(xs)
  %Equal.sym(Nat,B.value(B.zeros(k,p)),B.shift(k,B.value(p)),B.shifted(k,p)) :
    {Nat.add(_,B.value(B.zeros(k,q))) == Z.weight(Nat.add(k,1n+B.width(xs))) : Nat}
  %Equal.sym(Nat,B.value(B.zeros(k,q)),B.shift(k,B.value(q)),B.shifted(k,q)) :
    {Nat.add(B.shift(k,B.value(p)),_) == Z.weight(Nat.add(k,1n+B.width(xs))) : Nat}
  %B.scale_weight(k,1n+B.width(xs)) : {Nat.add(B.shift(k,B.value(p)),B.shift(k,B.value(q))) == _ : Nat}
  %odd(xs) : {Nat.add(B.shift(k,B.value(p)),B.shift(k,B.value(q))) == B.shift(k,_) : Nat}
  Equal.sym(Nat,B.shift(k,Nat.add(B.value(p),B.value(q))),Nat.add(B.shift(k,B.value(p)),B.shift(k,B.value(q))),
    B.shift_sum(k,B.value(p),B.value(q)))

def power(+p: List<&2,Nat>,+q: List<&2,Nat>,+t: List<&2,Bool>,
          w: {B.width(t) == 57n : Nat},
          l: {B.expand(p,64n) == B.zeros(6n,True{} <> t) : List<&2,Bool>},
          r: {B.expand(q,64n) == B.zeros(6n,True{} <> flip(t)) : List<&2,Bool>}) ->
  {Nat.add(B.value(B.expand(p,64n)),B.value(B.expand(q,64n))) == Z.weight(64n) : Nat}:
  %Equal.sym(List<&2,Bool>,B.expand(p,64n),B.zeros(6n,True{} <> t),l) :
    {Nat.add(B.value(_),B.value(B.expand(q,64n))) == Z.weight(64n) : Nat}
  %Equal.sym(List<&2,Bool>,B.expand(q,64n),B.zeros(6n,True{} <> flip(t)),r) :
    {Nat.add(B.value(B.zeros(6n,True{} <> t)),B.value(_)) == Z.weight(64n) : Nat}
  %w : {Nat.add(B.value(B.zeros(6n,True{} <> t)),B.value(B.zeros(6n,True{} <> flip(t)))) == Z.weight(7n+_) : Nat}
  scale(6n,t)

def fit(+p: List<&2,Nat>,a: {B.payload_width(p,42n) == 63n : Nat},b: {B.payload_width(p,43n) == 64n : Nat},
        c: {B.width(B.expand(p,63n)) == 63n : Nat}) ->
  Z.Below(B.value(B.expand(p,64n)),Z.weight(63n)):
  %b : Z.Below(B.value(B.expand(p,_)),Z.weight(63n))
  %B.expand_value(p,43n) : Z.Below(_,Z.weight(63n))
  %Equal.sym(Nat,B.payload_value(p),B.value(B.expand(p,B.payload_width(p,42n))),B.expand_value(p,42n)) : Z.Below(_,Z.weight(63n))
  %Equal.sym(Nat,B.payload_width(p,42n),63n,a) : Z.Below(B.value(B.expand(p,_)),Z.weight(63n))
  %c : Z.Below(B.value(B.expand(p,63n)),Z.weight(_))
  B.bounded(B.expand(p,63n))

def sign(+k: Nat,+x: Nat, ok: Z.Below(x,Z.weight(k))) -> {Z.high(k,x) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,Z.weight(k)),Z.sign_threshold(k,x)) : {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(x,Z.weight(k)),LT{},O.less(x,Z.weight(k),ok)) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

def zero(k: Nat) -> {Z.high(k,0n) == False{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+w: {==}

def exact(+k: Nat,+x: Nat,+y: Nat,nz: A.Truth(Nat.is_gt(x,0n)),ok: Z.Below(x,Z.weight(k)),
          total: {Nat.add(x,y) == Z.weight(1n+k) : Nat}) ->
  {S.checked(S.safe(S.Minus{},k,0n,x),S.difference(1n+k,0n,x)) == S.word(y) : S.Value}:
  match x:
    case 0n: match nz:
    case 1n+ +j:
      %Equal.sym(Bool,Z.high(k,1n+j),False{},sign(k,1n+j,ok)) :
        {S.checked(Bool.or(Bool.not(Bool.or(Z.high(k,0n),_)),S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))),S.difference(1n+k,0n,1n+j)) == S.word(y) : S.Value}
      %Equal.sym(Bool,Z.high(k,0n),False{},zero(k)) :
        {S.checked(Bool.or(Bool.not(Bool.or(_,False{})),S.test(S.Minus{},k,S.rank(k,0n),S.rank(k,1n+j))),S.difference(1n+k,0n,1n+j)) == S.word(y) : S.Value}
      %total : {S.word(Nat.sub(_,1n+j)) == S.word(y) : S.Value}
      %L.cancel(1n+j,y) : {S.word(Nat.sub(Nat.add(1n+j,y),1n+j)) == S.word(_) : S.Value}
      {==}

def nonzero(+p: List<&2,Nat>,+t: List<&2,Bool>,prefix: {B.expand(p,64n) == B.zeros(6n,True{} <> t) : List<&2,Bool>}) ->
  A.Truth(Nat.is_gt(B.value(B.expand(p,64n)),0n)):
  %Equal.sym(List<&2,Bool>,B.expand(p,64n),B.zeros(6n,True{} <> t),prefix) :
    A.Truth(Nat.is_gt(B.value(_),0n))
  Unit{}

def literal(+p: List<&2,Nat>,+q: List<&2,Nat>,nz: A.Truth(Nat.is_gt(B.value(B.expand(p,64n)),0n)),
            ok: Z.Below(B.value(B.expand(p,64n)),Z.weight(63n)),
            total: {Nat.add(B.value(B.expand(p,64n)),B.value(B.expand(q,64n))) == Z.weight(64n) : Nat}) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(p)) == S.word(B.value(B.expand(q,64n))) : S.Value}:
  exact(63n,B.value(B.expand(p,64n)),B.value(B.expand(q,64n)),nz,ok,total)

def bridge(+p: List<&2,Nat>,+q: List<&2,Nat>,+t: List<&2,Bool>,
           a: {B.payload_width(p,42n) == 63n : Nat},b: {B.payload_width(p,43n) == 64n : Nat},
           c: {B.width(B.expand(p,63n)) == 63n : Nat},w: {B.width(t) == 57n : Nat},
           +l: {B.expand(p,64n) == B.zeros(6n,True{} <> t) : List<&2,Bool>},
           r: {B.expand(q,64n) == B.zeros(6n,True{} <> flip(t)) : List<&2,Bool>}) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(p)) == S.word(B.value(B.expand(q,64n))) : S.Value}:
  literal(p,q,nonzero(p,t,l),fit(p,a,b,c),power(p,q,t,w,l,r))

# The positive literal is 64 + 4 * 128 + 61 * 16384. The signed Wasm
# immediate c0 fb 42 has this payload after extension to 64 bits.
def groups() -> List<&2,Nat>:
  [64n,123n,66n,127n,127n,127n,127n,127n,127n,1n]

def threshold() ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude([64n,4n,61n])) ==
   S.word(B.value(B.expand(groups(),64n))) : S.Value}:
  bridge([64n,4n,61n],groups(),
    B.expand([4n,61n],57n),{==},{==},{==},{==},{==},{==})

# A nonzero magnitude and its two's complement sum to the word modulus.
def wrapped(+w: Nat,+x: Nat,+y: Nat,nz: A.Truth(Nat.is_gt(x,0n)),
            total: {Nat.add(x,y) == Z.weight(w) : Nat}) ->
  {S.difference(w,0n,x) == y : Nat}:
  match x:
    case 0n: match nz:
    case 1n+ +j:
      %total : {Nat.sub(_,1n+j) == y : Nat}
      L.cancel(1n+j,y)

def negative(+k: Nat,+p: List<&2,Nat>,+q: List<&2,Nat>,+t: List<&2,Bool>,
             w: {Nat.add(k,1n+B.width(t)) == 64n : Nat},
             l: {B.expand(p,64n) == B.zeros(k,True{} <> t) : List<&2,Bool>},
             r: {B.expand(q,64n) == B.zeros(k,True{} <> flip(t)) : List<&2,Bool>},
             nz: A.Truth(Nat.is_gt(B.value(B.zeros(k,True{} <> t)),0n))) ->
  {S.difference(64n,0n,B.value(B.expand(p,64n))) == B.value(B.expand(q,64n)) : Nat}:
  %Equal.sym(List<&2,Bool>,B.expand(p,64n),B.zeros(k,True{} <> t),l) :
    {S.difference(64n,0n,B.value(_)) == B.value(B.expand(q,64n)) : Nat}
  %Equal.sym(List<&2,Bool>,B.expand(q,64n),B.zeros(k,True{} <> flip(t)),r) :
    {S.difference(64n,0n,B.value(B.zeros(k,True{} <> t))) == B.value(_) : Nat}
  %w : {S.difference(_,0n,B.value(B.zeros(k,True{} <> t))) == B.value(B.zeros(k,True{} <> flip(t))) : Nat}
  wrapped(Nat.add(k,1n+B.width(t)),B.value(B.zeros(k,True{} <> t)),B.value(B.zeros(k,True{} <> flip(t))),nz,scale(k,t))
