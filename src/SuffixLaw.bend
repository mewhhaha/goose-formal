import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Decimal.bend as Low
import ./DecimalScan.bend as D
import ./DecimalStep.bend as N
import ./DecimalText.bend as T
import ./DecimalWhole.bend as Whole
import ./RowReverse.bend as Rev
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SuffixRun.bend as R
import ./SuffixScan.bend as Scan
import ./SuffixText.bend as X

# Doubling moves the bound by one bit.
def halved(x: Nat) -> {Nat.div(Z.twice(x),2n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,Nat.div(Z.twice(1n+i),2n),1n+Nat.div(Z.twice(i),2n),Z.bump(Z.twice(i),0n)) : {_ == 1n+i : Nat}
      %Equal.sym(Nat,Nat.div(Z.twice(i),2n),i,halved(i)) : {1n+_ == 1n+i : Nat}
      {==}

def doubled(+w: Nat, x: Nat, clear: N.Clear(w,x)) -> N.Clear(1n+w,Z.twice(x)):
  match x:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,Nat.div(Z.twice(1n+i),2n),1n+i,halved(1n+i)) : {Z.high(w,_) == False{} : Bool}
      clear

def shifted(s: Nat, +w: Nat, +n: Nat, clear: N.Clear(w,n)) -> N.Clear(Nat.add(s,w),B.shift(s,n)):
  match s:
    case 0n: clear
    case 1n+ +i: doubled(Nat.add(i,w),B.shift(i,n),shifted(i,w,n,clear))

def small(+k: Nat, +x: Nat, clear: N.Clear(k,x)) -> {B.low(1n+k,x) == x : Nat}:
  Low.truncate(k,1n,x,N.small(k,x,clear))

def scaled(+l: Scan.Letter, +n: Nat, clear: N.Clear(Nat.sub(63n,Scan.shift(l)),n)) ->
  {B.low(64n,B.shift(Scan.shift(l),n)) == B.shift(Scan.shift(l),n) : Nat}:
  match l:
    case Scan.Absent{}: small(63n,n,clear)
    case Scan.Kilo{}: small(63n,B.shift(10n,n),shifted(10n,53n,n,clear))
    case Scan.Mega{}: small(63n,B.shift(20n,n),shifted(20n,43n,n,clear))
    case Scan.Giga{}: small(63n,B.shift(30n,n),shifted(30n,33n,n,clear))
    case Scan.Tera{}: small(63n,B.shift(40n,n),shifted(40n,23n,n,clear))

# The compiled range check on the number is the bound on its scaled value.
def fitting(+l: Scan.Letter, +n: Nat, +high: Bool, link: {Z.high(Nat.sub(63n,Scan.shift(l)),n) == high : Bool}) ->
  {S.choose(S.bit(Bool.not(Bool.or(False{},Bool.not(high)))),Scan.none(),
      S.Good{S.Pair{S.Word{B.low(64n,B.shift(Scan.shift(l),n))},S.Bit{True{}}}}) ==
    S.Good{Bool.pick(S.Atom,Bool.not(high),S.Pair{S.Word{B.shift(Scan.shift(l),n)},S.Bit{True{}}},X.none())} : S.Value}:
  match high:
    case True{}: {==}
    case False{}:
      %Equal.sym(Nat,B.low(64n,B.shift(Scan.shift(l),n)),B.shift(Scan.shift(l),n),scaled(l,n,link)) :
        {S.Good{S.Pair{S.Word{_},S.Bit{True{}}}} == S.Good{S.Pair{S.Word{B.shift(Scan.shift(l),n)},S.Bit{True{}}}} : S.Value}
      {==}

def Judged(+l: Scan.Letter, +r: S.Atom) -> Type:
  {Scan.judge(S.Exact{},S.word(Scan.shift(l)),S.Good{r}) == S.Good{X.scaled(r,Scan.shift(l))} : S.Value}

def number(+l: Scan.Letter, +n: Nat, clear: N.Clear(63n,n)) -> Judged(l,T.result(n,True{},True{})):
  match l:
    case Scan.Absent{}:
      +high = Z.high(63n,n)
      %Equal.sym(Bool,high,False{},clear) :
        {S.choose(S.bit(Bool.not(Bool.or(_,Bool.not(high)))),Scan.none(),S.Good{S.Pair{S.Word{B.low(64n,n)},S.Bit{True{}}}}) ==
          S.Good{Bool.pick(S.Atom,Bool.not(high),S.Pair{S.Word{n},S.Bit{True{}}},X.none())} : S.Value}
      fitting(Scan.Absent{},n,high,{==})
    case Scan.Kilo{}:
      +high = Z.high(53n,n)
      %Equal.sym(Bool,Z.high(63n,n),False{},clear) :
        {S.choose(S.bit(Bool.not(Bool.or(_,Bool.not(high)))),Scan.none(),S.Good{S.Pair{S.Word{B.low(64n,B.shift(10n,n))},S.Bit{True{}}}}) ==
          S.Good{Bool.pick(S.Atom,Bool.not(high),S.Pair{S.Word{B.shift(10n,n)},S.Bit{True{}}},X.none())} : S.Value}
      fitting(Scan.Kilo{},n,high,{==})
    case Scan.Mega{}:
      +high = Z.high(43n,n)
      %Equal.sym(Bool,Z.high(63n,n),False{},clear) :
        {S.choose(S.bit(Bool.not(Bool.or(_,Bool.not(high)))),Scan.none(),S.Good{S.Pair{S.Word{B.low(64n,B.shift(20n,n))},S.Bit{True{}}}}) ==
          S.Good{Bool.pick(S.Atom,Bool.not(high),S.Pair{S.Word{B.shift(20n,n)},S.Bit{True{}}},X.none())} : S.Value}
      fitting(Scan.Mega{},n,high,{==})
    case Scan.Giga{}:
      +high = Z.high(33n,n)
      %Equal.sym(Bool,Z.high(63n,n),False{},clear) :
        {S.choose(S.bit(Bool.not(Bool.or(_,Bool.not(high)))),Scan.none(),S.Good{S.Pair{S.Word{B.low(64n,B.shift(30n,n))},S.Bit{True{}}}}) ==
          S.Good{Bool.pick(S.Atom,Bool.not(high),S.Pair{S.Word{B.shift(30n,n)},S.Bit{True{}}},X.none())} : S.Value}
      fitting(Scan.Giga{},n,high,{==})
    case Scan.Tera{}:
      +high = Z.high(23n,n)
      %Equal.sym(Bool,Z.high(63n,n),False{},clear) :
        {S.choose(S.bit(Bool.not(Bool.or(_,Bool.not(high)))),Scan.none(),S.Good{S.Pair{S.Word{B.low(64n,B.shift(40n,n))},S.Bit{True{}}}}) ==
          S.Good{Bool.pick(S.Atom,Bool.not(high),S.Pair{S.Word{B.shift(40n,n)},S.Bit{True{}}},X.none())} : S.Value}
      fitting(Scan.Tera{},n,high,{==})

def failure(+l: Scan.Letter, +n: Nat) -> Judged(l,S.Pair{S.Word{n},S.Bit{False{}}}):
  match l:
    case Scan.Absent{}: {==}
    case Scan.Kilo{}: {==}
    case Scan.Mega{}: {==}
    case Scan.Giga{}: {==}
    case Scan.Tera{}: {==}

def result(+l: Scan.Letter, +n: Nat, +ok: Bool, +all: Bool, clear: N.Clear(63n,n)) -> Judged(l,T.result(n,ok,all)):
  match ok all:
    case False{} _: failure(l,0n)
    case True{} False{}: failure(l,n)
    case True{} True{}: number(l,n,clear)

def chosen(+l: Scan.Letter, +digit: Bool, +high: Bool, +n: Nat, +some: Bool, +more: S.Atom, clear: N.Clear(63n,n),
           after: @fit: {high == False{} : Bool} -> Judged(l,more), link: {high == high : Bool}) ->
  Judged(l,Bool.pick(S.Atom,digit,Bool.pick(S.Atom,high,T.result(0n,False{},False{}),more),T.result(n,some,False{}))):
  match digit high:
    case False{} _: result(l,n,some,False{},clear)
    case True{} True{}: failure(l,0n)
    case True{} False{}: after({==})

def judged(+l: Scan.Letter, +xs: List<&2,Nat>, +n: Nat, +some: Bool, clear: N.Clear(63n,n)) -> Judged(l,T.whole(xs,n,some)):
  match xs:
    case Nil{}: result(l,n,some,True{},clear)
    case +x <> +rest:
      +next = T.append(n,x)
      chosen(l,T.digit(x),Z.high(63n,next),n,some,T.whole(rest,next,True{}),clear,
        fit => judged(l,rest,next,True{},fit),{==})

def positive(+xs: List<&2,Nat>, clear: N.Clear(63n,S.count(xs))) -> {T.signed(xs) == xs : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %Equal.sym(Bool,Z.high(63n,1n+S.count(rest)),False{},clear) :
        {Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.order(False{},_,0n,1n+S.count(rest))),x <> rest,Nil{}) == x <> rest : List<&2,Nat>}
      {==}

def text(+xs: List<&2,Nat>, +len: Nat, +same: {S.count(xs) == len : Nat}, clear: N.Clear(63n,len)) ->
  {D.close(S.Exact{},S.word(len),D.trip(1n+len,S.Exact{},S.view(xs),S.word(0n),S.word(0n),S.word(0n))) ==
    S.Good{T.whole(xs,0n,False{})} : S.Value}:
  +z = S.word(0n)
  %same : {D.close(S.Exact{},S.word(_),D.trip(1n+_,S.Exact{},S.view(xs),z,z,z)) == S.Good{T.whole(xs,0n,False{})} : S.Value}
  %positive(xs,%Equal.sym(Nat,S.count(xs),len,same) : N.Clear(63n,_) clear) :
    {D.close(S.Exact{},S.word(S.count(xs)),D.trip(1n+S.count(xs),S.Exact{},S.view(xs),z,z,z)) == S.Good{T.whole(_,0n,False{})} : S.Value}
  Whole.exact(xs)

def front(+e: Nat, +xs: List<&2,Nat>, +fit: R.Fits(e,xs), clear: N.Clear(63n,e)) ->
  {Scan.number(S.Exact{},R.slice(Nat.is_le(e,S.count(xs)),e,xs)) == S.Good{T.whole(X.take(e,xs),0n,False{})} : S.Value}:
  +z = S.word(0n)
  +goal : S.Value = S.Good{T.whole(X.take(e,xs),0n,False{})}
  %Equal.sym(Bool,Nat.is_le(e,S.count(xs)),True{},fit) : {Scan.number(S.Exact{},R.slice(_,e,xs)) == goal : S.Value}
  %R.opened(e,xs) : {Scan.number(S.Exact{},_) == goal : S.Value}
  %Equal.sym(S.Value,D.trip(1n+e,S.Exact{},R.front(e,xs),z,z,z),D.trip(1n+e,S.Exact{},S.view(X.take(e,xs)),z,z,z),
      R.alone(1n+e,S.Exact{},e,xs,fit)) :
    {D.close(S.Exact{},S.word(e),_) == goal : S.Value}
  text(X.take(e,xs),e,R.taken(e,xs,fit),clear)

def either(a: Bool, b: Bool, +r: S.Atom) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),Scan.none(),S.Good{r}) == S.Good{Bool.pick(S.Atom,Bool.or(a,b),X.none(),r)} : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Sized(+l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>) -> Type:
  {Scan.ranged(S.Exact{},S.view(xs),S.word(e),S.word(Scan.shift(l))) == S.Good{X.sized(xs,e,Scan.shift(l))} : S.Value}

def ranged(+l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e)) -> Sized(l,e,xs):
  +p : S.Policy = S.Exact{}
  +s = Scan.shift(l)
  +zero = Nat.is_eq(e,0n)
  +read = Scan.number(p,R.slice(Nat.is_le(e,S.count(xs)),e,xs))
  +text = T.whole(X.take(e,xs),0n,False{})
  +goal : S.Value = S.Good{X.sized(xs,e,s)}
  %Equal.sym(Bool,Z.high(63n,e),False{},clear) :
    {S.choose(S.binary(S.Or{},p,S.bit(zero),S.bit(Cmp.is_gt(Z.order(_,False{},e,18n)))),Scan.none(),Scan.judge(p,S.word(s),read)) == goal : S.Value}
  %Equal.sym(S.Value,read,S.Good{text},front(e,xs,fit,clear)) :
    {S.choose(S.binary(S.Or{},p,S.bit(zero),S.bit(Nat.is_gt(e,18n))),Scan.none(),Scan.judge(p,S.word(s),_)) == goal : S.Value}
  %Equal.sym(S.Value,Scan.judge(p,S.word(s),S.Good{text}),S.Good{X.scaled(text,s)},judged(l,X.take(e,xs),0n,False{},{==})) :
    {S.choose(S.binary(S.Or{},p,S.bit(zero),S.bit(Nat.is_gt(e,18n))),Scan.none(),_) == goal : S.Value}
  either(zero,Nat.is_gt(e,18n),X.scaled(text,s))

def lower(i: Nat, n: Nat, fit: {Nat.is_le(1n+i,n) == True{} : Bool}) -> {Nat.is_le(i,n) == True{} : Bool}:
  match i n:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n:
      Empty.absurd({Nat.is_le(1n+i,0n) == True{} : Bool},%Equal.sym(Bool,False{},True{},fit) : A.Truth(_) Unit{})
    case 1n+i 1n+j: lower(i,j,fit)

def inner(i: Nat, n: Nat, fit: {Nat.is_le(1n+i,n) == True{} : Bool}) -> {Nat.is_lt(i,n) == True{} : Bool}:
  match i n:
    case 0n 0n: Empty.absurd({Nat.is_lt(0n,0n) == True{} : Bool},%Equal.sym(Bool,False{},True{},fit) : A.Truth(_) Unit{})
    case 0n 1n+j: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_lt(1n+i,0n) == True{} : Bool},%Equal.sym(Bool,False{},True{},fit) : A.Truth(_) Unit{})
    case 1n+i 1n+j: inner(i,j,fit)

# Keep the number open while the two forms of the step are compared.
def prior(+i: Nat, +j: Nat,
          eq: {S.calculate_at(63n,S.Minus{},False{},S.Exact{},S.word(i),S.word(1n)) == S.word(j) : S.Value}) ->
  {Scan.less(S.Exact{},S.word(i)) == S.word(j) : S.Value}:
  eq

# One byte before the open end e is i. The end stays open so that no step
# writes the bounds of a word out.
def Before(+e: Nat, +i: Nat) -> Data:
  {Scan.less(S.Exact{},S.word(e)) == S.word(i) : S.Value}

def Scaled(+e: Nat, +i: Nat, +xs: List<&2,Nat>, +k: Nat) -> Type:
  {Scan.scaled(S.Exact{},S.view(xs),S.word(e),S.word(k)) ==
    S.Good{X.sized(xs,Bool.pick(Nat,Nat.is_eq(k,0n),e,i),k)} : S.Value}

# A unit letter is not one of the digits.
def shorter(+l: Scan.Letter, +e: Nat, +i: Nat, +xs: List<&2,Nat>, +link: Before(e,i), +fit: R.Fits(i,xs), +clear: N.Clear(63n,i)) ->
  {S.seq(Scan.less(S.Exact{},S.word(e)),Scan.ranged(S.Exact{},S.view(xs),Scan.less(S.Exact{},S.word(e)),S.word(Scan.shift(l)))) ==
    S.Good{X.sized(xs,i,Scan.shift(l))} : S.Value}:
  +s = Scan.shift(l)
  %Equal.sym(S.Value,Scan.less(S.Exact{},S.word(e)),S.word(i),link) :
    {S.seq(_,Scan.ranged(S.Exact{},S.view(xs),_,S.word(s))) == S.Good{X.sized(xs,i,s)} : S.Value}
  ranged(l,i,xs,fit,clear)

def rest(+l: Scan.Letter, +e: Nat, +i: Nat, +xs: List<&2,Nat>, +link: Before(e,i), +fit: R.Fits(e,xs), +clear: N.Clear(63n,e),
         +inner: R.Fits(i,xs), +low: N.Clear(63n,i)) -> Scaled(e,i,xs,Scan.shift(l)):
  match l:
    case Scan.Absent{}: ranged(Scan.Absent{},e,xs,fit,clear)
    case Scan.Kilo{}: shorter(Scan.Kilo{},e,i,xs,link,inner,low)
    case Scan.Mega{}: shorter(Scan.Mega{},e,i,xs,link,inner,low)
    case Scan.Giga{}: shorter(Scan.Giga{},e,i,xs,link,inner,low)
    case Scan.Tera{}: shorter(Scan.Tera{},e,i,xs,link,inner,low)

def one(a: Bool, b: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b))

def named(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +f: Bool, +g: Bool, +h: Bool, +k: Bool) -> Nat:
  Bool.pick(Nat,Bool.or(a,b),10n,Bool.pick(Nat,Bool.or(c,d),20n,Bool.pick(Nat,Bool.or(f,g),30n,Bool.pick(Nat,Bool.or(h,k),40n,0n))))

def letter(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +f: Bool, +g: Bool, +h: Bool, +k: Bool, +e: Nat, +i: Nat, +xs: List<&2,Nat>,
           +link: Before(e,i), +fit: R.Fits(e,xs), +clear: N.Clear(63n,e), +inner: R.Fits(i,xs), +low: N.Clear(63n,i)) ->
  {Scan.scaled(S.Exact{},S.view(xs),S.word(e),S.choose(one(a,b),S.word(10n),S.choose(one(c,d),S.word(20n),
      S.choose(one(f,g),S.word(30n),S.choose(one(h,k),S.word(40n),S.word(0n)))))) ==
    S.Good{X.sized(xs,Bool.pick(Nat,Nat.is_eq(named(a,b,c,d,f,g,h,k),0n),e,i),named(a,b,c,d,f,g,h,k))} : S.Value}:
  match a b c d f g h k:
    case True{} _ _ _ _ _ _ _: rest(Scan.Kilo{},e,i,xs,link,fit,clear,inner,low)
    case False{} True{} _ _ _ _ _ _: rest(Scan.Kilo{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} True{} _ _ _ _ _: rest(Scan.Mega{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} False{} True{} _ _ _ _: rest(Scan.Mega{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} False{} False{} True{} _ _ _: rest(Scan.Giga{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} False{} False{} False{} True{} _ _: rest(Scan.Giga{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} False{} False{} False{} False{} True{} _: rest(Scan.Tera{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} False{} False{} False{} False{} False{} True{}: rest(Scan.Tera{},e,i,xs,link,fit,clear,inner,low)
    case False{} False{} False{} False{} False{} False{} False{} False{}: rest(Scan.Absent{},e,i,xs,link,fit,clear,inner,low)

def impossible(i: Nat, order: {Nat.is_lt(i,0n) == True{} : Bool}) -> Empty:
  match i:
    case 0n: %Equal.sym(Bool,False{},True{},order) : A.Truth(_) Unit{}
    case 1n+j: %Equal.sym(Bool,False{},True{},order) : A.Truth(_) Unit{}

def fetched(xs: List<&2,Nat>, i: Nat, fit: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}) -> {S.fetch(xs,i) == S.word(X.byte(xs,i)) : S.Value}:
  match xs i:
    case Nil{} i:
      Empty.absurd({S.Fault{} == S.word(X.byte(Nil{},i)) : S.Value},impossible(i,fit))
    case x <> rest 0n: {==}
    case x <> rest 1n+i: fetched(rest,i,fit)

def last(+e: Nat, +i: Nat, +xs: List<&2,Nat>, +link: Before(e,i), +inside: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}) ->
  {Scan.last(S.Exact{},S.view(xs),S.word(e)) == S.word(X.byte(xs,i)) : S.Value}:
  %Equal.sym(S.Value,Scan.less(S.Exact{},S.word(e)),S.word(i),link) :
    {S.apply(~S.index,S.view(xs),_) == S.word(X.byte(xs,i)) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.count(xs)),True{},inside) : {S.within(_,S.fetch(xs,i)) == S.word(X.byte(xs,i)) : S.Value}
  fetched(xs,i,inside)

def answer(+e: Nat, +i: Nat, +xs: List<&2,Nat>) -> S.Atom:
  +k = X.unit(X.byte(xs,i))
  X.sized(xs,Bool.pick(Nat,Nat.is_eq(k,0n),e,i),k)

def lettered(+e: Nat, +i: Nat, +xs: List<&2,Nat>, +link: Before(e,i), +some: {Nat.is_eq(e,0n) == False{} : Bool},
             +inside: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e),
             +inner: R.Fits(i,xs), +low: N.Clear(63n,i)) ->
  {Scan.suffix(S.Exact{},S.view(xs),S.word(e)) == S.Good{answer(e,i,xs)} : S.Value}:
  +p : S.Policy = S.Exact{}
  +x = Scan.last(p,S.view(xs),S.word(e))
  +b = X.byte(xs,i)
  %Equal.sym(Bool,Nat.is_eq(e,0n),False{},some) :
    {S.choose(S.bit(_),Scan.none(),S.seq(x,Scan.scaled(p,S.view(xs),S.word(e),Scan.unit(p,x)))) == S.Good{answer(e,i,xs)} : S.Value}
  %Equal.sym(S.Value,x,S.word(b),last(e,i,xs,link,inside)) :
    {S.seq(_,Scan.scaled(p,S.view(xs),S.word(e),Scan.unit(p,_))) == S.Good{answer(e,i,xs)} : S.Value}
  letter(Nat.is_eq(b,75n),Nat.is_eq(b,107n),Nat.is_eq(b,77n),Nat.is_eq(b,109n),Nat.is_eq(b,71n),Nat.is_eq(b,103n),
    Nat.is_eq(b,84n),Nat.is_eq(b,116n),e,i,xs,link,fit,clear,inner,low)

def sized(+e: Nat, +xs: List<&2,Nat>) -> S.Atom:
  +k = X.shift(xs,e)
  X.sized(xs,X.digits(e,k),k)

def same(x: Nat) -> {x == Nat.sub(x,0n) : Nat}:
  match x:
    case 0n: {==}
    case 1n+i: {==}

def picked(+i: Nat, +zero: Bool) -> {Bool.pick(Nat,zero,1n+i,i) == Bool.pick(Nat,zero,1n+i,Nat.sub(i,0n)) : Nat}:
  %same(i) : {Bool.pick(Nat,zero,1n+i,i) == Bool.pick(Nat,zero,1n+i,_) : Nat}
  {==}

def answered(+i: Nat, +xs: List<&2,Nat>) -> {answer(1n+i,i,xs) == sized(1n+i,xs) : S.Atom}:
  +k = X.unit(X.byte(xs,i))
  %picked(i,Nat.is_eq(k,0n)) : {X.sized(xs,Bool.pick(Nat,Nat.is_eq(k,0n),1n+i,i),k) == X.sized(xs,_,k) : S.Atom}
  {==}

# The facts about the byte before an end that is not zero.
def reach(+e: Nat, +i: Nat, +eq: {1n+i == e : Nat}, clear: N.Clear(63n,e)) -> Before(e,i):
  prior(e,i,%eq : {S.calculate_at(63n,S.Minus{},False{},S.Exact{},S.word(_),S.word(1n)) == S.word(i) : S.Value}
    Rev.previous(61n,i,S.Exact{},%Equal.sym(Nat,1n+i,e,eq) : N.Clear(63n,_) clear))

def within(+e: Nat, +i: Nat, +xs: List<&2,Nat>, +eq: {1n+i == e : Nat}, fit: R.Fits(e,xs)) -> {Nat.is_lt(i,S.count(xs)) == True{} : Bool}:
  inner(i,S.count(xs),%Equal.sym(Nat,1n+i,e,eq) : R.Fits(_,xs) fit)

def under(+e: Nat, +i: Nat, +xs: List<&2,Nat>, +eq: {1n+i == e : Nat}, fit: R.Fits(e,xs)) -> R.Fits(i,xs):
  lower(i,S.count(xs),%Equal.sym(Nat,1n+i,e,eq) : R.Fits(_,xs) fit)

def cleared(+e: Nat, +i: Nat, +eq: {1n+i == e : Nat}, clear: N.Clear(63n,e)) -> N.Clear(63n,i):
  Rev.clear(i,%Equal.sym(Nat,1n+i,e,eq) : N.Clear(63n,_) clear)

def told(+e: Nat, +i: Nat, +xs: List<&2,Nat>, eq: {1n+i == e : Nat}) -> {answer(e,i,xs) == sized(e,xs) : S.Atom}:
  %eq : {answer(_,i,xs) == sized(_,xs) : S.Atom}
  answered(i,xs)

def cut(+e: Nat, +i: Nat, +xs: List<&2,Nat>, eq: {1n+i == e : Nat}) ->
  {Bool.pick(Nat,X.either(X.byte(xs,i),66n,98n),i,e) == X.plain(xs,e) : Nat}:
  %eq : {Bool.pick(Nat,X.either(X.byte(xs,i),66n,98n),i,_) == X.plain(xs,_) : Nat}
  {==}

def some(+e: Nat, +i: Nat, eq: {1n+i == e : Nat}) -> {Nat.is_eq(e,0n) == False{} : Bool}:
  %eq : {Nat.is_eq(_,0n) == False{} : Bool}
  {==}

def positive_end(+e: Nat, +i: Nat, eq: {1n+i == e : Nat}) -> {Nat.is_gt(e,0n) == True{} : Bool}:
  %eq : {Nat.is_gt(_,0n) == True{} : Bool}
  {==}

def suffixed(+e: Nat, n: Nat, +xs: List<&2,Nat>, +eq: {n == e : Nat}, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e)) ->
  {Scan.suffix(S.Exact{},S.view(xs),S.word(e)) == S.Good{sized(e,xs)} : S.Value}:
  match n:
    case 0n:
      %eq : {Scan.suffix(S.Exact{},S.view(xs),S.word(_)) == S.Good{sized(_,xs)} : S.Value}
      {==}
    case 1n+ +i:
      %told(e,i,xs,eq) :
        {Scan.suffix(S.Exact{},S.view(xs),S.word(e)) == S.Good{_} : S.Value}
      lettered(e,i,xs,reach(e,i,eq,clear),some(e,i,eq),
        within(e,i,xs,eq,fit),fit,clear,under(e,i,xs,eq,fit),cleared(e,i,eq,clear))

def suffix(+e: Nat, +xs: List<&2,Nat>, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e)) ->
  {Scan.suffix(S.Exact{},S.view(xs),S.word(e)) == S.Good{sized(e,xs)} : S.Value}:
  suffixed(e,e,xs,{==},fit,clear)

def begun(+xs: List<&2,Nat>, +end: S.Value) -> S.Value:
  S.seq(end,Scan.suffix(S.Exact{},S.view(xs),end))

def marked(+a: Bool, +b: Bool, +e: Nat, +i: Nat, +xs: List<&2,Nat>, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e),
           +inner: R.Fits(i,xs), +low: N.Clear(63n,i)) ->
  {begun(xs,S.choose(one(a,b),S.word(i),S.word(e))) == S.Good{sized(Bool.pick(Nat,Bool.or(a,b),i,e),xs)} : S.Value}:
  match a b:
    case True{} _: suffix(i,xs,inner,low)
    case False{} True{}: suffix(i,xs,inner,low)
    case False{} False{}: suffix(e,xs,fit,clear)

def dropped(+a: Bool, +b: Bool, +e: Nat, +i: Nat, +xs: List<&2,Nat>, +link: Before(e,i), +fit: R.Fits(e,xs), +clear: N.Clear(63n,e),
            +inner: R.Fits(i,xs), +low: N.Clear(63n,i)) ->
  {begun(xs,S.choose(one(a,b),Scan.less(S.Exact{},S.word(e)),S.word(e))) == S.Good{sized(Bool.pick(Nat,Bool.or(a,b),i,e),xs)} : S.Value}:
  %Equal.sym(S.Value,Scan.less(S.Exact{},S.word(e)),S.word(i),link) :
    {begun(xs,S.choose(one(a,b),_,S.word(e))) == S.Good{sized(Bool.pick(Nat,Bool.or(a,b),i,e),xs)} : S.Value}
  marked(a,b,e,i,xs,fit,clear,inner,low)

def ended(+e: Nat, +i: Nat, +xs: List<&2,Nat>, +link: Before(e,i), +some: {Nat.is_gt(e,0n) == True{} : Bool},
          +inside: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e),
          +inner: R.Fits(i,xs), +low: N.Clear(63n,i)) ->
  {begun(xs,Scan.trimmed(S.Exact{},S.view(xs),S.word(e))) ==
    S.Good{sized(Bool.pick(Nat,X.either(X.byte(xs,i),66n,98n),i,e),xs)} : S.Value}:
  +p : S.Policy = S.Exact{}
  +b = X.byte(xs,i)
  +end = S.word(e)
  +x = Scan.last(p,S.view(xs),end)
  +goal : S.Value = S.Good{sized(Bool.pick(Nat,X.either(b,66n,98n),i,e),xs)}
  %Equal.sym(Bool,Z.high(63n,e),False{},clear) :
    {begun(xs,S.choose(S.binary(S.And{},p,S.bit(Cmp.is_gt(Z.order(_,False{},e,0n))),Scan.either(p,x,66n,98n)),Scan.less(p,end),end)) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_gt(e,0n),True{},some) :
    {begun(xs,S.choose(S.binary(S.And{},p,S.bit(_),Scan.either(p,x,66n,98n)),Scan.less(p,end),end)) == goal : S.Value}
  %Equal.sym(S.Value,x,S.word(b),last(e,i,xs,link,inside)) :
    {begun(xs,S.choose(S.binary(S.And{},p,S.bit(True{}),Scan.either(p,_,66n,98n)),Scan.less(p,end),end)) == goal : S.Value}
  dropped(Nat.is_eq(b,66n),Nat.is_eq(b,98n),e,i,xs,link,fit,clear,inner,low)

def ending(+e: Nat, n: Nat, +xs: List<&2,Nat>, +eq: {n == e : Nat}, +fit: R.Fits(e,xs), +clear: N.Clear(63n,e)) ->
  {begun(xs,Scan.trimmed(S.Exact{},S.view(xs),S.word(e))) == S.Good{sized(X.plain(xs,e),xs)} : S.Value}:
  match n:
    case 0n:
      %eq : {begun(xs,Scan.trimmed(S.Exact{},S.view(xs),S.word(_))) == S.Good{sized(X.plain(xs,_),xs)} : S.Value}
      {==}
    case 1n+ +i:
      %cut(e,i,xs,eq) :
        {begun(xs,Scan.trimmed(S.Exact{},S.view(xs),S.word(e))) == S.Good{sized(_,xs)} : S.Value}
      ended(e,i,xs,reach(e,i,eq,clear),positive_end(e,i,eq),
        within(e,i,xs,eq,fit),fit,clear,under(e,i,xs,eq,fit),cleared(e,i,eq,clear))

def whole(n: Nat) -> {Nat.is_le(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: whole(i)

def size(+xs: List<&2,Nat>, +clear: N.Clear(63n,S.count(xs))) -> {Scan.size(S.Exact{},S.view(xs)) == S.Good{X.size(xs)} : S.Value}:
  ending(S.count(xs),S.count(xs),xs,{==},whole(S.count(xs)),clear)
