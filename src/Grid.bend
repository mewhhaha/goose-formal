import Base
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./FloatFold.bend as F
import ./Rounding.bend as R

# Multiples of an integer grid. All inequalities are on naturals.
def Le(+a: Nat,+b: Nat) -> Type:
  Z.Below(a,1n+b)

def chain(+a: Nat,+b: Nat,+c: Nat, p: Le(a,b), q: Le(b,c)) -> Le(a,c):
  F.strict(a,b,1n+c,p,q)

def left(+k: Nat,+a: Nat,+b: Nat,p: Le(a,b)) -> Le(Nat.add(k,a),Nat.add(k,b)):
  match k:
    case 0n: p
    case 1n+i: left(i,a,b,p)

def right(+k: Nat,+a: Nat,+b: Nat,p: Le(a,b)) -> Le(Nat.add(a,k),Nat.add(b,k)):
  %A.swap(k,a) : Le(_,Nat.add(b,k))
  %A.swap(k,b) : Le(Nat.add(k,a),_)
  left(k,a,b,p)

def total(+a: Nat,+b: Nat,+c: Nat,+d: Nat, p: Le(a,c), q: Le(b,d)) ->
    Le(Nat.add(a,b),Nat.add(c,d)):
  chain(Nat.add(a,b),Nat.add(c,b),Nat.add(c,d),right(b,a,c,p),left(c,b,d,q))

def assoc(a: Nat,+b: Nat,+c: Nat) ->
    {Nat.add(Nat.add(a,b),c) == Nat.add(a,Nat.add(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+i:
      +i = i
      %assoc(i,b,c) : {1n+Nat.add(Nat.add(i,b),c) == 1n+_ : Nat}
      {==}

def rotate(+a: Nat,+b: Nat,+c: Nat) ->
    {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  %assoc(a,b,c) : {_ == Nat.add(b,Nat.add(a,c)) : Nat}
  %assoc(b,a,c) : {Nat.add(Nat.add(a,b),c) == _ : Nat}
  %A.swap(a,b) : {Nat.add(Nat.add(a,b),c) == Nat.add(_,c) : Nat}
  {==}

def none(n: Nat) -> {Nat.mul(n,0n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+i: none(i)

def grow(n: Nat,+b: Nat) -> {Nat.mul(n,1n+b) == Nat.add(n,Nat.mul(n,b)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+i:
      +i = i
      %rotate(b,i,Nat.mul(i,b)) : {1n+Nat.add(b,Nat.mul(i,1n+b)) == 1n+_ : Nat}
      %grow(i,b) : {1n+Nat.add(b,Nat.mul(i,1n+b)) == 1n+Nat.add(b,_) : Nat}
      {==}

def exchange(a: Nat,+b: Nat) -> {Nat.mul(a,b) == Nat.mul(b,a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat,Nat.mul(b,0n),0n,none(b))
    case 1n+i:
      +i = i
      %Equal.sym(Nat,Nat.mul(b,1n+i),Nat.add(b,Nat.mul(b,i)),grow(b,i)) :
        {Nat.mul(1n+i,b) == _ : Nat}
      %exchange(i,b) : {Nat.mul(1n+i,b) == Nat.add(b,_) : Nat}
      {==}

def distribute(a: Nat,+b: Nat,+c: Nat) ->
    {Nat.mul(Nat.add(a,b),c) == Nat.add(Nat.mul(a,c),Nat.mul(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+i:
      +i = i
      %Equal.sym(Nat,Nat.add(Nat.add(c,Nat.mul(i,c)),Nat.mul(b,c)),
          Nat.add(c,Nat.add(Nat.mul(i,c),Nat.mul(b,c))),assoc(c,Nat.mul(i,c),Nat.mul(b,c))) :
        {Nat.mul(Nat.add(1n+i,b),c) == _ : Nat}
      %distribute(i,b,c) :
        {Nat.mul(Nat.add(1n+i,b),c) == Nat.add(c,_) : Nat}
      {==}

def product(a: Nat,+b: Nat,+c: Nat) ->
    {Nat.mul(Nat.mul(a,b),c) == Nat.mul(a,Nat.mul(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+i:
      +i = i
      %product(i,b,c) : {Nat.mul(Nat.mul(1n+i,b),c) == Nat.add(Nat.mul(b,c),_) : Nat}
      distribute(b,Nat.mul(i,b),c)

def shuffle(+a: Nat,+b: Nat,+c: Nat) ->
    {Nat.mul(Nat.mul(a,b),c) == Nat.mul(Nat.mul(a,c),b) : Nat}:
  %Equal.sym(Nat,Nat.mul(Nat.mul(a,c),b),Nat.mul(a,Nat.mul(c,b)),product(a,c,b)) :
    {Nat.mul(Nat.mul(a,b),c) == _ : Nat}
  %exchange(b,c) : {Nat.mul(Nat.mul(a,b),c) == Nat.mul(a,_) : Nat}
  product(a,b,c)

def absurd(-P: Type,empty: Empty) -> P:
  match empty:

def never(n: Nat,p: Z.Below(n,0n)) -> Empty:
  match n:
    case 0n: p
    case 1n+_: p

def times(+a: Nat,+b: Nat,+k: Nat, p: Le(a,b)) -> Le(Nat.mul(a,k),Nat.mul(b,k)):
  match a b:
    case 0n _: Unit{}
    case 1n+i 0n: absurd(Le(Nat.mul(1n+i,k),0n),never(i,p))
    case 1n+i 1n+j:
      +i = i
      +j = j
      left(k,Nat.mul(i,k),Nat.mul(j,k),times(i,j,k,p))

def gap(+a: Nat,+b: Nat,+k: Nat,+d: Nat, order: Z.Below(a,b), bound: Le(d,k)) ->
    Le(Nat.add(d,Nat.mul(a,k)),Nat.mul(b,k)):
  chain(Nat.add(d,Nat.mul(a,k)),Nat.add(k,Nat.mul(a,k)),Nat.mul(b,k),
    right(Nat.mul(a,k),d,k,bound),times(1n+a,b,k,order))

# Two grid points less than one unit apart must be identical.
def unique(+a: Nat,+b: Nat,+d: Nat,
           p: Z.Below(Nat.mul(a,d),Nat.add(d,Nat.mul(b,d))),
           q: Z.Below(Nat.mul(b,d),Nat.add(d,Nat.mul(a,d)))) ->
    {Nat.mul(a,d) == Nat.mul(b,d) : Nat}:
  match a b:
    case 0n 0n: {==}
    case 1n+i 0n:
      +i = i
      absurd({Nat.mul(1n+i,d) == 0n : Nat},never(Nat.mul(i,d),F.cancel(d,Nat.mul(i,d),0n,p)))
    case 0n 1n+j:
      +j = j
      absurd({0n == Nat.mul(1n+j,d) : Nat},never(Nat.mul(j,d),F.cancel(d,Nat.mul(j,d),0n,q)))
    case 1n+i 1n+j:
      +i = i
      +j = j
      fine = F.cancel(d,Nat.mul(i,d),Nat.add(d,Nat.mul(j,d)),p)
      back = F.cancel(d,Nat.mul(j,d),Nat.add(d,Nat.mul(i,d)),q)
      %unique(i,j,d,fine,back) : {Nat.mul(1n+i,d) == Nat.add(d,_) : Nat}
      {==}

# The fine result y has error strictly less than one grid step d.
def Near(+x: Nat,+y: Nat,+d: Nat) -> Type:
  Z.Below(x,Nat.add(d,y)) & Z.Below(y,Nat.add(d,x))

def same_core(+i: Nat,+y: Nat,+d: Nat, near: Near(Nat.mul(i,d),Nat.mul(y,d),d)) ->
    {Nat.mul(y,d) == Nat.mul(i,d) : Nat}:
  (p,q) = near
  unique(y,i,d,q,p)

def same(+x: Nat,+y: Nat,+d: Nat,+r: Nat,+k: Nat,
         eq: {x == Nat.mul(Nat.mul(r,d),k) : Nat}) ->
    Near(x,Nat.mul(y,d),d) -> {Nat.mul(y,d) == x : Nat}:
  tie = Equal.trans(Nat,x,Nat.mul(Nat.mul(r,d),k),Nat.mul(Nat.mul(r,k),d),eq,shuffle(r,d,k))
  %Equal.sym(Nat,x,Nat.mul(Nat.mul(r,k),d),tie) :
    Near(_,Nat.mul(y,d),d) -> {Nat.mul(y,d) == _ : Nat}
  p => same_core(Nat.mul(r,k),y,d,p)

def Order(+s: Cmp,+a: Nat,+b: Nat) -> Type:
  match s:
    case LT{}: Z.Below(a,b)
    case EQ{}: {a == b : Nat}
    case GT{}: Z.Below(b,a)

def increase(+s: Cmp,+a: Nat,+b: Nat,p: Order(s,a,b)) -> Order(s,1n+a,1n+b):
  match s:
    case LT{}: p
    case GT{}: p
    case EQ{}:
      %p : {1n+a == 1n+_ : Nat}
      {==}

def compare(+a: Nat,+b: Nat) -> Order(Nat.cmp(a,b),a,b):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: Unit{}
    case 1n+_ 0n: Unit{}
    case 1n+i 1n+j:
      +i = i
      +j = j
      increase(Nat.cmp(i,j),i,j,compare(i,j))

def Choice(+x: Nat,+y: Nat,+mid: Nat,+odd: Bool) -> Type:
  {R.nearest(y,mid,odd) == R.nearest(x,mid,odd) : Bool}

def contradiction(+x: Nat,+y: Nat, near: Near(x,y,0n)) -> Empty:
  match x y:
    case 0n 0n:
      (a,b) = near
      a
    case 0n 1n+_:
      (a,b) = near
      b
    case 1n+_ 0n:
      (a,b) = near
      a
    case 1n+i 1n+j: contradiction(i,j,near)

def lower(+x: Nat,+y: Nat,+mid: Nat,+d: Nat,+odd: Bool,
          far: Le(Nat.add(d,x),mid), near: Near(x,y,d)) ->
    Choice(x,y,mid,odd):
  match d:
    case 0n: absurd(Choice(x,y,mid,odd),contradiction(x,y,near))
    case 1n+i:
      (a,b) = near
      F.double_round(LT{},x,y,mid,i,odd,(far,b))

def upper(+x: Nat,+y: Nat,+mid: Nat,+d: Nat,+odd: Bool,
          far: Le(Nat.add(d,mid),x), near: Near(x,y,d)) ->
    Choice(x,y,mid,odd):
  match d:
    case 0n: absurd(Choice(x,y,mid,odd),contradiction(x,y,near))
    case 1n+i:
      (a,b) = near
      F.double_round(GT{},x,y,mid,i,odd,(far,a))

def centered(+r: Nat,+y: Nat,+d: Nat,+k: Nat,+odd: Bool,
    near: Near(Nat.mul(Nat.mul(r,d),k),Nat.mul(y,d),d)) ->
    Choice(Nat.mul(Nat.mul(r,d),k),Nat.mul(y,d),Nat.mul(Nat.mul(r,d),k),odd):
  +mid = Nat.mul(Nat.mul(r,d),k)
  F.double_round(EQ{},mid,Nat.mul(y,d),mid,0n,odd,
    ({==},same(mid,y,d,r,k,{==},near)))

# Compare the exact and first-rounded ratios against a target midpoint.
# x = a*k, mid = r*d*k. d cannot span a gap between unequal multiples of k.
def around(+s: Cmp,+a: Nat,+r: Nat,+d: Nat,+k: Nat,+y: Nat,+odd: Bool,
           enough: Le(d,k), order: Order(s,a,Nat.mul(r,d))) ->
    Near(Nat.mul(a,k),Nat.mul(y,d),d) ->
    Choice(Nat.mul(a,k),Nat.mul(y,d),Nat.mul(Nat.mul(r,d),k),odd):
  match s:
    case LT{}:
      near => lower(Nat.mul(a,k),Nat.mul(y,d),Nat.mul(Nat.mul(r,d),k),d,odd,
        gap(a,Nat.mul(r,d),k,d,order,enough),near)
    case GT{}:
      near => upper(Nat.mul(a,k),Nat.mul(y,d),Nat.mul(Nat.mul(r,d),k),d,odd,
        gap(Nat.mul(r,d),a,k,d,order,enough),near)
    case EQ{}:
      %Equal.sym(Nat,a,Nat.mul(r,d),order) :
        Near(Nat.mul(_,k),Nat.mul(y,d),d) ->
        Choice(Nat.mul(_,k),Nat.mul(y,d),Nat.mul(Nat.mul(r,d),k),odd)
      near => centered(r,y,d,k,odd,near)

def pair(+x: Nat) -> Nat:
  Nat.add(x,x)

def split(+x: Nat,+n: Nat) ->
    {Nat.mul(x,1n+1n+n) == Nat.add(pair(x),Nat.mul(n,x)) : Nat}:
  %Equal.sym(Nat,Nat.add(pair(x),Nat.mul(n,x)),Nat.add(x,Nat.add(x,Nat.mul(n,x))),
      assoc(x,x,Nat.mul(n,x))) :
    {Nat.mul(x,1n+1n+n) == _ : Nat}
  exchange(x,1n+1n+n)

def before(+x: Nat,+d: Nat,+k: Nat, both: Le(pair(x),d) & Le(pair(x),d)) ->
    Le(Nat.add(d,Nat.mul(x,1n+1n+k)),Nat.mul(d,1n+1n+k)):
  (p,q) = both
  %Equal.sym(Nat,Nat.mul(d,1n+1n+k),Nat.add(pair(d),Nat.mul(k,d)),split(d,k)) :
    Le(Nat.add(d,Nat.mul(x,1n+1n+k)),_)
  %Equal.sym(Nat,Nat.mul(x,1n+1n+k),Nat.add(pair(x),Nat.mul(k,x)),split(x,k)) :
    Le(Nat.add(d,_),Nat.add(pair(d),Nat.mul(k,d)))
  %assoc(d,pair(x),Nat.mul(k,x)) :
    Le(_,Nat.add(pair(d),Nat.mul(k,d)))
  limited = chain(x,pair(x),d,F.smaller(x,x),q)
  %exchange(x,k) : Le(Nat.add(Nat.add(d,pair(x)),_),Nat.add(pair(d),Nat.mul(k,d)))
  %exchange(d,k) : Le(Nat.add(Nat.add(d,pair(x)),Nat.mul(x,k)),Nat.add(pair(d),_))
  total(Nat.add(d,pair(x)),Nat.mul(x,k),pair(d),Nat.mul(d,k),left(d,pair(x),d,p),times(x,d,k,limited))

def initial(+r: Nat,+d: Nat) -> Le(d,Nat.mul(1n+r,d)):
  %A.swap(Nat.mul(r,d),d) : Le(d,_)
  F.smaller(Nat.mul(r,d),d)

# Extremely small results have a large scaled denominator. An exact
# magnitude no larger than a quarter unit is below every midpoint
# even with a full fine-grid unit of error.
def tiny(+a: Nat,+r: Nat,+d: Nat,+k: Nat,+y: Nat,+odd: Bool,
         small: Le(pair(a),d), near: Near(Nat.mul(a,1n+1n+k),Nat.mul(y,d),d)) ->
    Choice(Nat.mul(a,1n+1n+k),Nat.mul(y,d),Nat.mul(Nat.mul(1n+r,d),1n+1n+k),odd):
  +fine = Nat.add(2n,k)
  +x = Nat.mul(a,fine)
  +mid = Nat.mul(Nat.mul(1n+r,d),fine)
  far = chain(Nat.add(d,x),Nat.mul(d,fine),mid,before(a,d,k,F.repeat(pair(a),1n+d,small)),
          times(d,Nat.mul(1n+r,d),fine,initial(r,d)))
  lower(x,Nat.mul(y,d),mid,d,odd,far,near)
