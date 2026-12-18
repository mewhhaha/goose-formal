import Base
import ./Arithmetic.bend as M
import ./Bounds.bend as A
import ./Slices.bend as L
import ./Bits.bend as B
import ./Division.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G

# The only two traps are zero and the exact pair MIN / -1.
def boundary(+bits: Nat,x: Nat) -> Bool:
  match x:
    case 0n: False{}
    case 1n+i: Nat.is_eq(1n+i,Z.weight(bits))

def ones(+bits: Nat,x: Nat) -> Bool:
  match x:
    case 0n: Nat.is_eq(0n,Z.mask(bits))
    case 1n+i: Nat.is_eq(1n+i,Z.mask(bits))

def minus_one(+bits: Nat,+x: Nat,p: {S.negative_equal(0n,x) == Nat.is_eq(x,Z.mask(bits)) : Bool}) ->
  {S.negative_equal(0n,x) == ones(bits,x) : Bool}:
  match x:
    case 0n: p
    case 1n+i: p

def valid(x: Nat,+y: Nat) -> Bool:
  overflow = Bool.and(boundary(63n,x),ones(64n,y))
  Bool.not(Bool.or(Nat.is_eq(y,0n),overflow))

def minus_min(+k: Nat,+x: Nat,p: {Z.mask(Nat.sub(64n,k)) == 1n : Nat}) ->
  {S.negative_equal(k,x) == Nat.is_eq(x,Z.weight(k)) : Bool}:
  %Equal.sym(Bool,S.negative_equal(k,x),Nat.is_eq(x,B.boundary(True{},k)),G.boundary_equal(k,x)) :
    {_ == Nat.is_eq(x,Z.weight(k)) : Bool}
  %Equal.sym(Nat,Z.mask(Nat.sub(64n,k)),1n,p) :
    {Nat.is_eq(x,B.shift(k,_)) == Nat.is_eq(x,Z.weight(k)) : Bool}
  %B.unit_weight(k) : {Nat.is_eq(x,B.shift(k,1n)) == Nat.is_eq(x,_) : Bool}
  {==}

def minimum(+k: Nat,+x: Nat,p: {Z.mask(Nat.sub(64n,k)) == 1n : Nat}) ->
  {S.negative_equal(k,x) == boundary(k,x) : Bool}:
  match x:
    case 0n: minus_min(k,0n,p)
    case 1n++i: minus_min(k,1n+i,p)

def guard(+zero: Bool,+a: Bool,+b: Bool,+x: Bool,+y: Bool,p: {a == x : Bool},q: {b == y : Bool}) ->
  {Bool.not(Bool.or(zero,Bool.and(a,b))) == Bool.not(Bool.or(zero,Bool.and(x,y))) : Bool}:
  %p : {Bool.not(Bool.or(zero,Bool.and(a,b))) == Bool.not(Bool.or(zero,Bool.and(_,y))) : Bool}
  %q : {Bool.not(Bool.or(zero,Bool.and(a,b))) == Bool.not(Bool.or(zero,Bool.and(a,_))) : Bool}
  {==}

law safe:
  for +x: Nat
  for +y: Nat
  {S.div_safe(x,y) == valid(x,y) : Bool}

def safe(x,y):
  +x = x
  +y = y
  guard(Nat.is_eq(y,0n),S.negative_equal(63n,x),S.negative_equal(0n,y),
    boundary(63n,x),ones(64n,y),minimum(63n,x,{==}),minus_one(64n,y,G.minus_one(y)))

def encode(width: Nat,answer: D.Answer) -> Nat:
  match answer:
    case D.Nonnegative{x}: x
    case D.Negative{tail}: Nat.sub(Z.weight(width),1n+tail)
    case _: 0n

# The quotient of the magnitudes truncates toward zero after the
# sign is restored. A zero quotient has a unique representation.
def signed(+width: Nat,+neg: Bool,+q: Nat) ->
  {S.signed_bits(width,neg,q) == encode(width,D.number(neg,q)) : Nat}:
  match neg q:
    case False{} 0n: {==}
    case False{} 1n+i: {==}
    case True{} 0n: {==}
    case True{} 1n+i: {==}

def sign(+x: Nat) -> Bool:
  Z.high(63n,x)

def magnitude(+x: Nat) -> Nat:
  S.absolute(sign(x),x)

def truncated(x: Nat,y: Nat) -> Nat:
  match x y:
    case 0n _: 0n
    case _ 0n: 0n
    case 1n++i 1n++j:
      neg = Bool.xor(sign(1n+i),sign(1n+j))
      encode(64n,D.number(neg,Nat.div(magnitude(1n+i),magnitude(1n+j))))

def result(+x: Nat,+y: Nat) -> {S.quotient(x,y) == truncated(x,y) : Nat}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: {==}
    case 1n++i 1n++j:
      signed(64n,Bool.xor(sign(1n+i),sign(1n+j)),Nat.div(magnitude(1n+i),magnitude(1n+j)))

law division:
  for +x: Nat
  for +y: Nat
  {S.divide(False{},x,y) == S.checked(valid(x,y),truncated(x,y)) : S.Value}

def division(x,y):
  +x = x
  +y = y
  %safe(x,y) : {S.divide(False{},x,y) == S.checked(_,truncated(x,y)) : S.Value}
  %result(x,y) : {S.divide(False{},x,y) == S.checked(S.div_safe(x,y),_) : S.Value}
  {==}

# For nonnegative x, the rounding formula in check_align adds strictly
# less than one divisor. No power-of-two assumption is needed.
def rounded(+x: Nat,+m: Nat) -> Nat:
  Nat.mul(Nat.div(Nat.add(x,m),1n+m),1n+m)

def padding(x: Nat,+m: Nat) -> Nat:
  Nat.sub(m,Nat.mod(Nat.add(x,m),1n+m))

def ceiling(+x: Nat,+m: Nat,+r: Nat,+v: Nat,
            split: {Nat.add(x,m) == Nat.add(r,v) : Nat} & Z.Below(r,1n+m)) ->
  {v == Nat.add(x,Nat.sub(m,r)) : Nat}:
  (eq,h) = split
  +d = Nat.sub(m,r)
  +out = Nat.add(x,d)
  %L.cancel(r,v) : {_ == out : Nat}
  %eq : {Nat.sub(_,r) == out : Nat}
  %M.restore(m,r,h) : {Nat.sub(Nat.add(x,_),r) == out : Nat}
  %B.associate(x,d,r) : {Nat.sub(_,r) == out : Nat}
  %A.swap(r,out) : {Nat.sub(_,r) == out : Nat}
  L.cancel(r,out)

law alignment:
  for +x: Nat
  for +m: Nat
  {rounded(x,m) == Nat.add(x,padding(x,m)) : Nat} & Z.Below(padding(x,m),1n+m)

def alignment(x,m):
  +x = x
  +m = m
  +r = Nat.mod(Nat.add(x,m),1n+m)
  (ceiling(x,m,r,rounded(x,m),D.magnitude(Nat.add(x,m),m)),M.remainder(m,r))
