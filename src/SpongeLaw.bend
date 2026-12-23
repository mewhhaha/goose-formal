import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ByteCursor.bend as Y
import ./Positive.bend as P
import ./Residue.bend as Residue
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Wasm.bend as W

# Checked evaluation of the two loops follows the text. The cursor is the
# number of bytes that are already consumed.
def Clear(+k: Nat, +x: Nat) -> Data:
  {Z.high(k,x) == False{} : Bool}

def nothing(n: Nat, fit: Z.Below(n,0n)) -> Empty:
  match n:
    case 0n: fit
    case 1n+i: fit

def left(a: Nat, +b: Nat, w: Nat, fit: Z.Below(Nat.add(a,b),w)) -> Z.Below(a,w):
  match a w:
    case 0n 0n: nothing(b,fit)
    case 0n 1n+j: Unit{}
    case 1n+i 0n: fit
    case 1n+i 1n+j: left(i,b,j,fit)

def small(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> Clear(k,x):
  Y.low(Z.high(k,x),
    %Equal.sym(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),Z.within(k,x)) : {_ == True{} : Bool}
    Residue.smaller(x,Z.weight(k),fit))

def fit(+k: Nat, +x: Nat, clear: Clear(k,x)) -> Z.Below(x,Z.weight(k)):
  P.below(k,x,%Equal.sym(Bool,Z.high(k,x),False{},clear) : {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value} {==})

def part(+k: Nat, +a: Nat, +b: Nat, clear: Clear(k,Nat.add(a,b))) -> Clear(k,a):
  small(k,a,left(a,b,Z.weight(k),fit(k,Nat.add(a,b),clear)))

# Both numbers below the sign bit compare as plain numbers.
def plain(+a: Nat, +b: Nat, +x: Clear(63n,a), +y: Clear(63n,b)) -> {Z.compare(a,b) == Nat.cmp(a,b) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,a),False{},x) : {Z.order(_,Z.high(63n,b),a,b) == Nat.cmp(a,b) : Cmp}
  %Equal.sym(Bool,Z.high(63n,b),False{},y) : {Z.order(False{},_,a,b) == Nat.cmp(a,b) : Cmp}
  {==}

def below(a: Nat, +b: Nat) -> {Cmp.is_le(Nat.cmp(a,Nat.add(a,b))) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i b: below(i,b)

def under(a: Nat, +b: Nat) -> {Cmp.is_lt(Nat.cmp(a,Nat.add(a,1n+b))) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+i: under(i,b)

def equal(a: Nat) -> {Cmp.is_lt(Nat.cmp(a,Nat.add(a,0n))) == False{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+i: equal(i)

def above(a: Nat, i: Nat, order: {Nat.is_le(1n+i,a) == True{} : Bool}) -> {Cmp.is_le(Nat.cmp(a,i)) == False{} : Bool}:
  match a i:
    case 0n 0n: Equal.sym(Bool,False{},True{},order)
    case 0n 1n+j: Equal.sym(Bool,False{},True{},order)
    case 1n+k 0n: {==}
    case 1n+k 1n+j: above(k,j,order)

# A negative limit. Below eight bytes the last start of a block wraps.
def odd(x: Nat, +s: Nat) -> {Z.quotient(1n+Z.twice(x),s) == Nat.add(x,s) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,Z.quotient(1n+Z.twice(1n+i),s),1n+Z.quotient(1n+Z.twice(i),s),Z.bump(1n+Z.twice(i),s)) : {_ == 1n+Nat.add(i,s) : Nat}
      %Equal.sym(Nat,Z.quotient(1n+Z.twice(i),s),Nat.add(i,s),odd(i,s)) : {1n+_ == 1n+Nat.add(i,s) : Nat}
      {==}

def even(x: Nat, +s: Nat) -> {Z.quotient(Z.twice(x),s) == Nat.add(x,s) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Nat,Z.quotient(Z.twice(1n+i),s),1n+Z.quotient(Z.twice(i),s),Z.bump(Z.twice(i),s)) : {_ == 1n+Nat.add(i,s) : Nat}
      %Equal.sym(Nat,Z.quotient(Z.twice(i),s),Nat.add(i,s),even(i,s)) : {1n+_ == 1n+Nat.add(i,s) : Nat}
      {==}

def zero(k: Nat) -> {Z.high(1n+k,0n) == Z.high(k,0n) : Bool}:
  match k:
    case 0n: {==}
    case 1n+i: {==}

def upper(b: Bool, +k: Nat, x: Nat) -> {Z.high(1n+k,B.push(b,x)) == Z.high(k,x) : Bool}:
  match b x:
    case False{} 0n: zero(k)
    case False{} 1n+ +i:
      %Equal.sym(Nat,Nat.div(Z.twice(1n+i),2n),1n+i,
          %A.right_zero(1n+i) : {Z.quotient(Z.twice(1n+i),0n) == _ : Nat}
          even(1n+i,0n)) : {Z.high(k,_) == Z.high(k,1n+i) : Bool}
      {==}
    case True{} +x:
      %Equal.sym(Nat,Nat.div(1n+Z.twice(x),2n),x,
          %A.right_zero(x) : {Z.quotient(1n+Z.twice(x),0n) == _ : Nat}
          odd(x,0n)) : {Z.high(k,_) == Z.high(k,x) : Bool}
      {==}

def full(k: Nat) -> {Z.high(k,Z.mask(1n+k)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+ +i:
      %Equal.sym(Bool,Z.high(1n+i,B.push(True{},Z.mask(1n+i))),Z.high(i,Z.mask(1n+i)),upper(True{},i,Z.mask(1n+i))) : {_ == True{} : Bool}
      full(i)

def three(+a: Bool, +b: Bool, +c: Bool, +k: Nat, +x: Nat) ->
  {Z.high(3n+k,B.push(a,B.push(b,B.push(c,x)))) == Z.high(k,x) : Bool}:
  Equal.trans(Bool,Z.high(3n+k,B.push(a,B.push(b,B.push(c,x)))),Z.high(2n+k,B.push(b,B.push(c,x))),Z.high(k,x),
    upper(a,2n+k,B.push(b,B.push(c,x))),
    Equal.trans(Bool,Z.high(2n+k,B.push(b,B.push(c,x))),Z.high(1n+k,B.push(c,x)),Z.high(k,x),
      upper(b,1n+k,B.push(c,x)),upper(c,k,x)))

def beyond(i: Nat, few: {Nat.is_lt(i,0n) == True{} : Bool}) -> Empty:
  match i:
    case 0n: %Equal.sym(Bool,False{},True{},few) : A.Truth(_) Unit{}
    case 1n+j: %Equal.sym(Bool,False{},True{},few) : A.Truth(_) Unit{}

def none(x: Nat) -> {Nat.sub(x,0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+i: {==}

def below_zero(+k: Nat, +x: Nat, j: Nat, few: {Nat.is_lt(j,8n) == True{} : Bool}) ->
  {Z.high(3n+k,Nat.sub(1n+Z.twice(1n+Z.twice(1n+Z.twice(x))),j)) == Z.high(k,x) : Bool}:
  match j:
    case 0n: three(True{},True{},True{},k,x)
    case 1n: three(False{},True{},True{},k,x)
    case 2n: three(True{},False{},True{},k,x)
    case 3n: three(False{},False{},True{},k,x)
    case 4n: three(True{},True{},False{},k,x)
    case 5n: three(False{},True{},False{},k,x)
    case 6n: three(True{},False{},False{},k,x)
    case 7n:
      +y = Z.twice(Z.twice(Z.twice(x)))
      %Equal.sym(Nat,Nat.sub(y,0n),y,none(y)) : {Z.high(3n+k,_) == Z.high(k,x) : Bool}
      three(False{},False{},False{},k,x)
    case 8n+ +i:
      Empty.absurd({Z.high(3n+k,Nat.sub(1n+Z.twice(1n+Z.twice(1n+Z.twice(x))),8n+i)) == Z.high(k,x) : Bool},
        beyond(i,few))

# Keep the width open so that the sign weight stays symbolic.
def wrapped(+k: Nat, +j: Nat, +few: {Nat.is_lt(j,8n) == True{} : Bool}) ->
  {Z.high(3n+k,Nat.sub(Z.weight(4n+k),1n+j)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(3n+k,Nat.sub(Z.weight(4n+k),1n+j)),Z.high(k,Z.mask(1n+k)),below_zero(k,Z.mask(1n+k),j,few)) :
    {_ == True{} : Bool}
  full(k)

def fewer(j: Nat, few: {Nat.is_lt(1n+j,8n) == True{} : Bool}) -> {Nat.is_lt(j,8n) == True{} : Bool}:
  match j:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+i: Empty.absurd({Nat.is_lt(8n+i,8n) == True{} : Bool},beyond(1n+i,few))

def lower(i: Nat, n: Nat, fit: {Nat.is_le(1n+i,n) == True{} : Bool}) -> {Nat.is_le(i,n) == True{} : Bool}:
  match i n:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: Empty.absurd({False{} == True{} : Bool},%Equal.sym(Bool,False{},True{},fit) : A.Truth(_) Unit{})
    case 1n+i 1n+j: lower(i,j,fit)

def prior(+k: Nat, +x: Nat, clear: Clear(k,1n+x)) -> Clear(k,x):
  part(k,x,1n,%Equal.sym(Nat,Nat.add(x,1n),1n+x,A.swap(x,1n)) : Clear(k,_) clear)

def signed(+k: Nat, +a: Nat, +b: Nat) -> Cmp:
  Z.order(Z.high(k,a),Z.high(k,b),a,b)

def order(+k: Nat, +at: Nat, +y: Nat, +x: Clear(k,at), +high: Bool, +link: {Z.high(k,y) == high : Bool},
          less: {Cmp.is_le(Z.order(False{},high,at,y)) == False{} : Bool}) -> {Cmp.is_le(signed(k,at,y)) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(k,at),False{},x) : {Cmp.is_le(Z.order(_,Z.high(k,y),at,y)) == False{} : Bool}
  %Equal.sym(Bool,Z.high(k,y),high,link) : {Cmp.is_le(Z.order(False{},_,at,y)) == False{} : Bool}
  less

def nil(k: Nat) -> Clear(k,0n):
  match k:
    case 0n: {==}
    case 1n+i: {==}

# With c + 1 bytes missing, the last start of a block lies before the
# cursor or is negative.
def short(x: Nat, c: Nat, +k: Nat, +at: Nat, +clear: Clear(3n+k,at), +own: Clear(3n+k,x),
          +inside: {Nat.is_le(x,at) == True{} : Bool}, +few: {Nat.is_lt(c,8n) == True{} : Bool}) ->
  {Cmp.is_le(signed(3n+k,at,S.difference(4n+k,x,1n+c))) == False{} : Bool}:
  match x c:
    case 0n +c: order(3n+k,at,Nat.sub(Z.weight(4n+k),1n+c),clear,True{},wrapped(k,c,few),{==})
    case 1n 0n: order(3n+k,at,0n,clear,False{},nil(3n+k),above(at,0n,inside))
    case 2n+ +i 0n: order(3n+k,at,1n+i,clear,False{},prior(3n+k,1n+i,own),above(at,1n+i,inside))
    case 1n+ +i 1n+ +d: short(i,d,k,at,clear,prior(3n+k,i,own),lower(i,at,inside),fewer(d,few))

# The bytes from a position on. There is no answer past the end.
def drop(at: Nat, xs: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match at xs:
    case 0n data: Some{data}
    case 1n+i Nil{}: None{}
    case 1n+i x <> rest: drop(i,rest)

def From(+at: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) -> Data:
  {drop(at,xs) == Some{ys} : Maybe<&2,List<&2,Nat>>}

def some(m: Maybe<&2,List<&2,Nat>>, other: List<&2,Nat>) -> List<&2,Nat>:
  match m:
    case Some{xs}: xs
    case None{}: other

def here(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +e: From(0n,xs,ys)) -> {ys == xs : List<&2,Nat>}:
  Equal.sym(List<&2,Nat>,xs,ys,%e : {xs == some(_,xs) : List<&2,Nat>} {==})

def empty(m: Maybe<&2,List<&2,Nat>>) -> Bool:
  match m:
    case Some{xs}: False{}
    case None{}: True{}

def nowhere(-P: Type, +ys: List<&2,Nat>, e: {None{} == Some{ys} : Maybe<&2,List<&2,Nat>>}) -> P:
  Empty.absurd(P,%e : A.Truth(empty(_)) Unit{})

def total(+at: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +e: From(at,xs,ys)) -> {S.count(xs) == Nat.add(at,S.count(ys)) : Nat}:
  match at xs:
    case 0n +data:
      %Equal.sym(List<&2,Nat>,ys,data,here(data,ys,e)) : {S.count(data) == S.count(_) : Nat}
      {==}
    case 1n+ +i Nil{}: nowhere({S.count(Nil{}) == Nat.add(1n+i,S.count(ys)) : Nat},ys,e)
    case 1n+ +i x <> +rest:
      %total(i,rest,ys,e) : {1n+S.count(rest) == 1n+_ : Nat}
      {==}

# Every byte of a block is inside, and the block is the next eight bytes.
def window(+at: Nat, +xs: List<&2,Nat>, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat,
           +rest: List<&2,Nat>, +yes: S.Value, +o: From(at,xs,a <> b <> c <> d <> e <> f <> g <> h <> rest)) ->
  {R.every(xs,at,yes) == yes : S.Value} & {R.block(xs,at) == R.eight(a,b,c,d,e,f,g,h) : Nat} & From(Nat.add(at,8n),xs,rest):
  match at xs:
    case 0n +data:
      %here(data,a <> b <> c <> d <> e <> f <> g <> h <> rest,o) :
        {R.every(_,0n,yes) == yes : S.Value} & {R.block(_,0n) == R.eight(a,b,c,d,e,f,g,h) : Nat} & From(8n,_,rest)
      ({==},{==},{==})
    case 1n+ +i Nil{}:
      nowhere({R.every(Nil{},1n+i,yes) == yes : S.Value} & {R.block(Nil{},1n+i) == R.eight(a,b,c,d,e,f,g,h) : Nat} &
        From(Nat.add(1n+i,8n),Nil{},rest),a <> b <> c <> d <> e <> f <> g <> h <> rest,o)
    case 1n+ +i x <> +tail: window(i,tail,a,b,c,d,e,f,g,h,rest,yes,o)

def one(+at: Nat, +xs: List<&2,Nat>, +a: Nat, +rest: List<&2,Nat>, +o: From(at,xs,a <> rest)) ->
  {R.held(xs,at) == True{} : Bool} & {W.byte(xs,at) == a : Nat} & From(Nat.add(at,1n),xs,rest):
  match at xs:
    case 0n +data:
      %here(data,a <> rest,o) : {R.held(_,0n) == True{} : Bool} & {W.byte(_,0n) == a : Nat} & From(1n,_,rest)
      ({==},{==},{==})
    case 1n+ +i Nil{}:
      nowhere({R.held(Nil{},1n+i) == True{} : Bool} & {W.byte(Nil{},1n+i) == a : Nat} & From(Nat.add(1n+i,1n),Nil{},rest),a <> rest,o)
    case 1n+ +i x <> +tail: one(i,tail,a,rest,o)

# A step inside the text neither overflows nor wraps.
def advance(+at: Nat, +by: Nat, +clear: Clear(63n,Nat.add(at,by))) ->
  {S.safe(S.Plus{},63n,at,by) == True{} : Bool} & {S.sum(64n,at,by) == Nat.add(at,by) : Nat}:
  (P.safe(63n,at,by,fit(63n,Nat.add(at,by),clear)),
    P.residue(64n,at,by,P.extend(63n,Nat.add(at,by),fit(63n,Nat.add(at,by),clear))))

def bits(j: Nat) -> Nat:
  match j:
    case 0n: 0n
    case 1n+i: 8n+bits(i)

def slot(j: Nat, few: {Nat.is_lt(j,8n) == True{} : Bool}) ->
  {B.low(6n,bits(j)) == bits(j) : Nat} & {S.sum(64n,bits(j),8n) == 8n+bits(j) : Nat}:
  match j:
    case 0n: ({==},{==})
    case 1n: ({==},{==})
    case 2n: ({==},{==})
    case 3n: ({==},{==})
    case 4n: ({==},{==})
    case 5n: ({==},{==})
    case 6n: ({==},{==})
    case 7n: ({==},{==})
    case 8n+ +i:
      Empty.absurd({B.low(6n,bits(8n+i)) == bits(8n+i) : Nat} & {S.sum(64n,bits(8n+i),8n) == 8n+bits(8n+i) : Nat},beyond(i,few))
