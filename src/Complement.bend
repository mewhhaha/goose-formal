import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Groups.bend as F
import ./Leb.bend as D
import ./Mask.bend as M
import ./Signed.bend as Z

# Nonnegative x is represented by (False,x), negative -1-x by (True,x).
# With this convention an arithmetic shift divides x in both cases.
def flip(sign: Bool, bit: Bool) -> Bool:
  match sign:
    case True{}:
      Bool.not(bit)
    case False{}:
      bit

def cancel(+s: Bool, +b: Bool) -> {flip(s,flip(s,b)) == b : Bool}:
  match s b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def word(n: Nat, +s: Bool, +x: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+i:
      B.push(flip(s,B.odd(x)),word(i,s,B.half(x)))

def bounded(b: Bool, +n: Nat, +x: Nat, p: Z.Below(x,Z.weight(n))) ->
  Z.Below(B.push(b,x),Z.weight(1n+n)):
  match b:
    case True{}:
      B.doubled(x,Z.mask(n),p)
    case False{}:
      B.lower(Z.twice(x),Z.weight(1n+n),B.doubled(x,Z.mask(n),p))

def fits(n: Nat, +s: Bool, +x: Nat) -> Z.Below(word(n,s,x),Z.weight(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      +i = i
      bounded(flip(s,B.odd(x)),i,word(i,s,B.half(x)),fits(i,s,B.half(x)))

def plain(n: Nat, +x: Nat) -> {word(n,False{},x) == B.low(n,x) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      %B.low_step(i,x) : {word(1n+i,False{},x) == _ : Nat}
      %plain(i,B.half(x)) : {word(1n+i,False{},x) == B.push(B.odd(x),_) : Nat}
      {==}

def zeros(n: Nat) -> {word(n,False{},0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %Equal.sym(Nat,word(i,False{},0n),0n,zeros(i)) : {Z.twice(_) == 0n : Nat}
      {==}

def ones(n: Nat) -> {word(n,True{},0n) == Z.mask(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %ones(i) : {word(1n+i,True{},0n) == 1n+Z.twice(_) : Nat}
      {==}

def take(+n: Nat, +s: Bool, +b: Bool, +x: Nat) ->
  {word(1n+n,s,B.push(b,x)) == B.push(flip(s,b),word(n,s,x)) : Nat}:
  %M.low_bit(b,x) : {word(1n+n,s,B.push(b,x)) == B.push(flip(s,_),word(n,s,x)) : Nat}
  %M.rest(b,x) : {word(1n+n,s,B.push(b,x)) == B.push(flip(s,B.odd(B.push(b,x))),word(n,s,_)) : Nat}
  {==}

law inverse:
  for +n: Nat
  for +s: Bool
  for +x: Nat
  {word(n,s,word(n,s,x)) == B.low(n,x) : Nat}

def inverse(n,s,x):
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +lo = B.odd(x)
      +hi = B.half(x)
      +v = word(1n+i,s,x)
      %B.low_step(i,x) : {word(1n+i,s,v) == _ : Nat}
      %cancel(s,lo) : {word(1n+i,s,v) == B.push(_,B.low(i,hi)) : Nat}
      %inverse(i,s,hi) : {word(1n+i,s,v) == B.push(flip(s,flip(s,lo)),_) : Nat}
      take(i,s,flip(s,lo),word(i,s,hi))

law upper:
  for +n: Nat
  for +k: Nat
  for +s: Bool
  for +x: Nat
  {B.high(n,word(Nat.add(n,k),s,x)) == word(k,s,B.high(n,x)) : Nat}

def upper(n,k,s,x):
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +b = flip(s,B.odd(x))
      +tail = word(Nat.add(i,k),s,B.half(x))
      %Equal.sym(Nat,B.half(B.push(b,tail)),tail,M.rest(b,tail)) :
        {B.high(i,_) == word(k,s,B.high(1n+i,x)) : Nat}
      upper(i,k,s,B.half(x))

law lower:
  for +n: Nat
  for +k: Nat
  for +s: Bool
  for +x: Nat
  {B.low(n,word(Nat.add(n,k),s,x)) == word(n,s,x) : Nat}

def lower(n,k,s,x):
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +b = flip(s,B.odd(x))
      +tail = word(Nat.add(i,k),s,B.half(x))
      %lower(i,k,s,B.half(x)) : {B.low(1n+i,B.push(b,tail)) == B.push(b,_) : Nat}
      M.kept_bit(i,b,tail)

# The complemented low n bits represent -1-x modulo 2^n.
def pair(+b: Bool, +lo: Nat, +hi: Nat) ->
  {Nat.add(B.push(Bool.not(b),lo),B.push(b,hi)) == 1n+Z.twice(Nat.add(lo,hi)) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Nat,Z.twice(Nat.add(lo,hi)),Nat.add(Z.twice(lo),Z.twice(hi)),B.twice_add(lo,hi)) : {Nat.add(Z.twice(lo),1n+Z.twice(hi)) == 1n+_ : Nat}
      A.right_succ(Z.twice(lo),Z.twice(hi))
    case False{}:
      %Equal.sym(Nat,Z.twice(Nat.add(lo,hi)),Nat.add(Z.twice(lo),Z.twice(hi)),B.twice_add(lo,hi)) : {Nat.add(1n+Z.twice(lo),Z.twice(hi)) == 1n+_ : Nat}
      {==}

law negative:
  for +n: Nat
  for +x: Nat
  {Nat.add(word(n,True{},x),B.low(n,x)) == Z.mask(n) : Nat}

def negative(n,x):
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      +q = B.half(x)
      +v = word(1n+i,True{},x)
      %B.low_step(i,x) : {Nat.add(v,_) == Z.mask(1n+i) : Nat}
      %negative(i,q) : {Nat.add(v,B.push(B.odd(x),B.low(i,q))) == 1n+Z.twice(_) : Nat}
      pair(B.odd(x),word(i,True{},q),B.low(i,q))

def one(x: Nat, fit: Z.Below(x,1n)) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      Empty.absurd({1n+y == 0n : Nat},B.impossible(y,fit))

def zero(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(n))) ->
  {B.high(n,x) == 0n : Nat}:
  one(B.high(n,x),D.quotient(n,0n,x,%Equal.sym(Nat,Nat.add(n,0n),n,A.right_zero(n)) : Z.Below(x,Z.weight(_)) fit))

def empty(n: Nat) -> {B.shift(n,0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %Equal.sym(Nat,B.shift(i,0n),0n,empty(i)) : {Z.twice(_) == 0n : Nat}
      {==}

def small(+n: Nat, +x: Nat, eq: {B.high(n,x) == 0n : Nat}) -> Z.Below(x,Z.weight(n)):
  %D.reconstruct(n,x) : Z.Below(_,Z.weight(n))
  %Equal.sym(Nat,B.high(n,x),0n,eq) : Z.Below(B.join(n,B.low(n,x),_),Z.weight(n))
  %Equal.sym(Nat,B.shift(n,0n),0n,empty(n)) : Z.Below(Nat.add(B.low(n,x),_),Z.weight(n))
  %Equal.sym(Nat,Nat.add(B.low(n,x),0n),B.low(n,x),A.right_zero(B.low(n,x))) : Z.Below(_,Z.weight(n))
  B.low_fits(n,x)

def same(b: Bool) -> {flip(b,b) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Removing the sign leaves exactly n magnitude bits, including the
# minimum signed input where all n magnitude bits become ones.
law magnitude:
  for +n: Nat
  for +x: Nat
  Z.Below(word(1n+n,B.test(n,x),x),Z.weight(n))

def magnitude(n,x):
  +n = n
  +s = B.test(n,x)
  +v = word(1n+n,s,x)
  small(n,v,
    %A.swap(n,1n) : {B.high(n,word(_,s,x)) == 0n : Nat}
    %Equal.sym(Nat,B.high(n,word(Nat.add(n,1n),s,x)),word(1n,s,B.high(n,x)),upper(n,1n,s,x)) : {_ == 0n : Nat}
    %Equal.sym(Bool,flip(s,s),False{},same(s)) : {B.push(_,0n) == 0n : Nat}
    {==})

def top(+s: Bool) -> {Nat.is_ne(word(1n,s,0n),0n) == s : Bool}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def sign(+n: Nat, +s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(n))) ->
  {Z.high(n,word(1n+n,s,x)) == s : Bool}:
  +v = word(1n+n,s,x)
  %Equal.sym(Bool,Z.high(n,v),Nat.is_ne(B.high(n,v),0n),F.large(n,v)) :
    {_ == s : Bool}
  %A.swap(n,1n) : {Nat.is_ne(B.high(n,word(_,s,x)),0n) == s : Bool}
  %Equal.sym(Nat,B.high(n,word(Nat.add(n,1n),s,x)),word(1n,s,B.high(n,x)),upper(n,1n,s,x)) : {Nat.is_ne(_,0n) == s : Bool}
  %Equal.sym(Nat,B.high(n,x),0n,zero(n,x,fit)) :
    {Nat.is_ne(word(1n,s,_),0n) == s : Bool}
  top(s)

def padding(n: Nat, k: Nat, s: Bool, x: Nat) -> Nat:
  B.join(n,x,word(k,s,0n))

def filled(+n: Nat, +k: Nat, +s: Bool, +x: Nat) ->
  {B.fill(s,n,k,x) == padding(n,k,s,x) : Nat}:
  match s:
    case True{}:
      %Equal.sym(Nat,word(k,True{},0n),Z.mask(k),ones(k)) :
        {B.fill(True{},n,k,x) == B.join(n,x,_) : Nat}
      A.swap(B.shift(n,Z.mask(k)),x)
    case False{}:
      %Equal.sym(Nat,word(k,False{},0n),0n,zeros(k)) : {x == B.join(n,x,_) : Nat}
      %Equal.sym(Nat,B.shift(n,0n),0n,empty(n)) : {x == Nat.add(x,_) : Nat}
      Equal.sym(Nat,Nat.add(x,0n),x,A.right_zero(x))

law widen:
  for +n: Nat
  for +k: Nat
  for +s: Bool
  for +x: Nat
  for fit: Z.Below(x,Z.weight(n))
  {B.fill(s,n,k,word(n,s,x)) == word(Nat.add(n,k),s,x) : Nat}

def widen(n,k,s,x,fit):
  +n = n
  +v = word(Nat.add(n,k),s,x)
  %Equal.sym(Nat,B.fill(s,n,k,word(n,s,x)),padding(n,k,s,word(n,s,x)),filled(n,k,s,word(n,s,x))) :
    {_ == v : Nat}
  %zero(n,x,fit) : {B.join(n,word(n,s,x),word(k,s,_)) == v : Nat}
  %upper(n,k,s,x) : {B.join(n,word(n,s,x),_) == v : Nat}
  %lower(n,k,s,x) : {B.join(n,_,B.high(n,v)) == v : Nat}
  D.reconstruct(n,v)

def grow(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(n))) ->
  Z.Below(x,Z.weight(1n+n)):
  %A.swap(n,1n) : Z.Below(x,Z.weight(_))
  A.filled(False{},n,1n,x,fit)

# An arithmetic shift replicates the old sign in every vacated bit.
# The resulting pattern is the re-encoding of the smaller magnitude.
def shift_by(+k: Nat, +n: Nat, +s: Bool, +x: Nat,
             fit: Z.Below(x,Z.weight(Nat.add(k,n))) & Z.Below(x,Z.weight(Nat.add(k,n)))) ->
  {B.fill(Z.high(Nat.add(k,n),word(Nat.add(k,1n+n),s,x)),1n+n,k,B.high(k,word(Nat.add(k,1n+n),s,x))) ==
   word(Nat.add(k,1n+n),s,B.high(k,x)) : Nat}:
  (p,q) = fit
  +width = Nat.add(k,1n+n)
  +v = word(width,s,x)
  +a = B.high(k,x)
  %Equal.sym(Bool,Z.high(Nat.add(k,n),v),s,
    %Equal.sym(Nat,width,1n+Nat.add(k,n),A.right_succ(k,n)) : {Z.high(Nat.add(k,n),word(_,s,x)) == s : Bool}
    sign(Nat.add(k,n),s,x,p)) :
    {B.fill(_,1n+n,k,B.high(k,v)) == word(width,s,a) : Nat}
  %Equal.sym(Nat,B.high(k,v),word(1n+n,s,a),upper(k,1n+n,s,x)) :
    {B.fill(s,1n+n,k,_) == word(width,s,a) : Nat}
  %A.swap(1n+n,k) : {B.fill(s,1n+n,k,word(1n+n,s,a)) == word(_,s,a) : Nat}
  widen(1n+n,k,s,a,grow(n,a,D.quotient(k,n,x,q)))

def shift(+n: Nat, +s: Bool, +x: Nat,
          fit: Z.Below(x,Z.weight(7n+n)) & Z.Below(x,Z.weight(7n+n))) ->
  {B.fill(Z.high(7n+n,word(8n+n,s,x)),1n+n,7n,B.high(7n,word(8n+n,s,x))) ==
   word(8n+n,s,B.high(7n,x)) : Nat}:
  shift_by(7n,n,s,x,fit)

# Separate use sites can need the same finite bound, for example to
# establish a sign test and to justify a shift by seven bits.
def twice(+x: Nat, +bound: Nat, fit: Z.Below(x,bound)) -> Z.Below(x,bound) & Z.Below(x,bound):
  match x bound:
    case _ 0n:
      match fit:
    case 0n 1n+n:
      (Unit{},Unit{})
    case 1n+i 1n+j:
      twice(i,j,fit)
