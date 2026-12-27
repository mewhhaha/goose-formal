import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Residue.bend as R
import ./Positive.bend as P
import ./Bounds.bend as A
import ./Threshold.bend as T
import ./DistanceCells.bend as C

def below(+x: Nat,+n: Nat,fit: {Nat.is_lt(x,n) == True{} : Bool}) -> Z.Below(x,n):
  R.below(x,n,%Equal.sym(Bool,Nat.is_lt(x,n),True{},fit) : A.Truth(_) Unit{})

def widen(+x: Nat,+n: Nat,+k: Nat,a: {Nat.is_lt(x,n) == True{} : Bool},b: {Nat.is_lt(n,1n+k) == True{} : Bool}) ->
  {Nat.is_lt(x,k) == True{} : Bool}:
  R.smaller(x,k,T.grow(x,n,k,below(x,n,a),below(n,1n+k,b)))

def less(+x: Nat,+n: Nat,+k: Nat,a: {Nat.is_lt(x,n) == True{} : Bool},b: {Nat.is_lt(n,k) == True{} : Bool}) ->
  {Nat.is_lt(x,k) == True{} : Bool}:
  widen(x,n,k,a,C.small(n,k,b))

# Rows have length 65. At most another 64 increments can affect a
# chosen value. A rejected candidate can be one unit higher.
def word(+x: Nat,fit: {Nat.is_lt(x,131n) == True{} : Bool}) -> Z.Below(x,Z.weight(63n)):
  %Equal.sym(Nat,63n,Nat.add(55n,8n),{==}) : Z.Below(x,Z.weight(_))
  P.widen(55n,8n,x,below(x,256n,widen(x,131n,256n,fit,{==})))

def low(+bits: Nat,+x: Nat,fit: Z.Below(x,Z.weight(bits))) -> {Z.high(bits,x) == False{} : Bool}:
  +k = Z.weight(bits)
  %Equal.sym(Bool,Z.high(bits,x),Nat.is_ge(x,k),Z.sign_threshold(bits,x)) : {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(x,k),LT{},O.less(x,k,fit)) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

def high(+x: Nat,fit: {Nat.is_lt(x,131n) == True{} : Bool}) -> {Z.high(63n,x) == False{} : Bool}:
  low(63n,x,word(x,fit))

def offset(+x: Nat,+y: Nat,+extra: Nat,ok: {Nat.is_lt(x,y) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(x,extra),Nat.add(y,extra)) == True{} : Bool}:
  match x y:
    case 0n 0n: C.fail({Nat.is_lt(extra,extra) == True{} : Bool},ok)
    case 1n+i 0n: C.fail({Nat.is_lt(1n+Nat.add(i,extra),extra) == True{} : Bool},ok)
    case 0n 1n++j:
      %Equal.sym(Nat,Nat.add(1n+j,extra),Nat.add(extra,1n+j),A.swap(1n+j,extra)) : {Nat.is_lt(extra,_) == True{} : Bool}
      R.more(extra,j)
    case 1n+i 1n+j: offset(i,j,extra,ok)

def limit(+i: Nat,ok: {Nat.is_lt(i,65n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(i,64n),129n) == True{} : Bool}:
  offset(i,65n,64n,ok)

def order(+x: Nat,+y: Nat,small: {Nat.is_lt(x,131n) == True{} : Bool},other: {Nat.is_lt(y,131n) == True{} : Bool}) ->
  {Z.compare(x,y) == Nat.cmp(x,y) : Cmp}:
  %Equal.sym(Bool,Z.high(63n,x),False{},high(x,small)) :
    {Z.order(_,Z.high(63n,y),x,y) == Nat.cmp(x,y) : Cmp}
  %Equal.sym(Bool,Z.high(63n,y),False{},high(y,other)) :
    {Z.order(False{},_,x,y) == Nat.cmp(x,y) : Cmp}
  {==}

def continues(+x: Nat,+y: Nat,+ok: {Nat.is_lt(x,y) == True{} : Bool},+top: {Nat.is_lt(y,131n) == True{} : Bool}) ->
  {S.binary(S.SignedLt{},S.Exact{},S.word(x),S.word(y)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Cmp,Z.compare(x,y),Nat.cmp(x,y),order(x,y,less(x,y,131n,ok,top),top)) :
    {S.bit(Cmp.is_lt(_)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(x,y),True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

def exits(+x: Nat,+top: {Nat.is_lt(x,131n) == True{} : Bool}) ->
  {S.binary(S.SignedLt{},S.Exact{},S.word(x),S.word(x)) == S.bit(False{}) : S.Value}:
  %Equal.sym(Cmp,Z.compare(x,x),Nat.cmp(x,x),order(x,x,top,top)) :
    {S.bit(Cmp.is_lt(_)) == S.bit(False{}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(x,x),False{},R.same(x)) : {S.bit(_) == S.bit(False{}) : S.Value}
  {==}

def add(+x: Nat,+y: Nat,+ok: {Nat.is_lt(Nat.add(x,y),131n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(y)) == S.word(Nat.add(x,y)) : S.Value}:
  P.exact(63n,x,y,(word(Nat.add(x,y),ok),word(Nat.add(x,y),ok)))

def next(+x: Nat,+ok: {Nat.is_lt(x,130n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(1n+x) : S.Value}:
  %A.swap(x,1n) : {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(_) : S.Value}
  add(x,1n,%Equal.sym(Nat,Nat.add(x,1n),1n+x,A.swap(x,1n)) : {Nat.is_lt(_,131n) == True{} : Bool} ok)

def first(+x: Nat,ok: {Nat.is_lt(x,65n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) == S.word(1n+x) : S.Value}:
  next(x,widen(x,65n,130n,ok,{==}))

def nothing(x: Nat) -> {S.difference(64n,x,0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+n: {==}

def positive(+bits: Nat,+x: Nat,+y: Nat,
             a: {Z.high(bits,1n+x) == False{} : Bool},b: {Z.high(bits,1n+y) == False{} : Bool}) ->
  {S.safe(S.Minus{},bits,1n+x,1n+y) == True{} : Bool}:
  +test = S.test(S.Minus{},bits,S.rank(bits,1n+x),S.rank(bits,1n+y))
  %Equal.sym(Bool,Z.high(bits,1n+x),False{},a) :
    {Bool.or(Bool.not(Bool.or(_,Z.high(bits,1n+y))),test) == True{} : Bool}
  %Equal.sym(Bool,Z.high(bits,1n+y),False{},b) :
    {Bool.or(Bool.not(Bool.or(False{},_)),test) == True{} : Bool}
  {==}

def subtract(+x: Nat,+y: Nat,ok: {Nat.is_lt(1n+x,131n) == True{} : Bool},
             fit: {Nat.is_lt(1n+y,131n) == True{} : Bool}) ->
  {S.safe(S.Minus{},63n,1n+x,1n+y) == True{} : Bool}:
  positive(63n,x,y,high(1n+x,ok),high(1n+y,fit))

def debit(+x: Nat,+y: Nat,ok: {S.safe(S.Minus{},63n,x,y) == True{} : Bool}) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(x),S.word(y)) ==
   S.word(S.difference(64n,x,y)) : S.Value}:
  +n = S.difference(64n,x,y)
  %Equal.sym(Bool,S.safe(S.Minus{},63n,x,y),True{},ok) : {S.checked(_,n) == S.word(n) : S.Value}
  {==}

def cancellation(k: Nat,+x: Nat) ->
  {S.difference(64n,Nat.add(k,x),k) == x : Nat}:
  match k:
    case 0n: nothing(x)
    case 1n+j: cancellation(j,x)

def equality(+a: Nat,+b: Nat,+x: Nat,ends: {a == Nat.add(b,x) : Nat}) ->
  {S.difference(64n,a,b) == x : Nat}:
  %Equal.sym(Nat,a,Nat.add(b,x),ends) : {S.difference(64n,_,b) == x : Nat}
  cancellation(b,x)

def restore(+a: Nat,+b: Nat,+x: Nat,ok: {S.safe(S.Minus{},63n,a,b) == True{} : Bool},
            ends: {a == Nat.add(b,x) : Nat}) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(a),S.word(b)) == S.word(x) : S.Value}:
  %equality(a,b,x,ends) :
    {S.calculate(S.Minus{},False{},S.Exact{},S.word(a),S.word(b)) == S.word(_) : S.Value}
  debit(a,b,ok)

def prior(+x: Nat,ok: {Nat.is_lt(1n+x,65n) == True{} : Bool}) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(1n+x),S.word(1n)) == S.word(x) : S.Value}:
  restore(1n+x,1n,x,subtract(x,0n,widen(1n+x,65n,131n,ok,{==}),{==}),{==})

def earlier(+x: Nat,ok: {Nat.is_lt(2n+x,65n) == True{} : Bool}) ->
  {S.calculate(S.Minus{},False{},S.Exact{},S.word(2n+x),S.word(2n)) == S.word(x) : S.Value}:
  restore(2n+x,2n,x,subtract(1n+x,1n,widen(2n+x,65n,131n,ok,{==}),{==}),{==})

def room(+x: Nat,+n: Nat,fit: {Nat.is_lt(x,1n+n) == True{} : Bool}) ->
  {Nat.add(x,Nat.sub(n,x)) == n : Nat}:
  match x n:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n 0n: C.fail({Nat.add(1n,Nat.sub(0n,1n)) == 0n : Nat},fit)
    case 2n++i 0n: C.fail({Nat.add(2n+i,Nat.sub(0n,2n+i)) == 0n : Nat},fit)
    case 1n++i 1n++k:
      %room(i,k,fit) : {Nat.add(1n+i,Nat.sub(1n+k,1n+i)) == 1n+_ : Nat}
      {==}
