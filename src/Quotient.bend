import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Division.bend as D
import ./Shift.bend as H
import ./Signed.bend as Z
import ./Slices.bend as L

# A nonnegative dividend and a positive divisor permit the unsigned
# instruction even when the original operation has signed i64 type.
def Direct(+mod: Bool, +m: Nat, +limit: Nat, +x: Nat) -> Type:
  {D.source(mod,False{},limit,False{},False{},x,1n+m) ==
   D.machine(mod,True{},limit,False{},False{},x,1n+m) : D.Answer}

def direct(+mod: Bool, +m: Nat, +limit: Nat, +x: Nat) -> Direct(mod,m,limit,x):
  match mod:
    case True{}: {==}
    case False{}: {==}

def product(+k: Nat, +q: Nat) ->
  {B.shift(k,q) == Nat.mul(q,Z.weight(k)) : Nat}:
  match q:
    case 0n: C.empty(k)
    case 1n+ +i:
      %Equal.sym(Nat,B.shift(k,1n+i),Nat.add(B.shift(k,1n),B.shift(k,i)),B.shift_sum(k,1n,i)) :
        {_ == Nat.mul(1n+i,Z.weight(k)) : Nat}
      %B.unit_weight(k) : {Nat.add(B.shift(k,1n),B.shift(k,i)) == Nat.add(_,Nat.mul(i,Z.weight(k))) : Nat}
      %product(k,i) : {Nat.add(B.shift(k,1n),B.shift(k,i)) == Nat.add(B.shift(k,1n),_) : Nat}
      {==}

def unshift(+k: Nat, +x: Nat) -> {B.high(k,B.shift(k,x)) == x : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +v = B.shift(n,x)
      %Equal.sym(Nat,B.half(Z.twice(v)),v,B.halve(v)) : {B.high(n,_) == x : Nat}
      unshift(n,x)

def unique(+k: Nat, +r: Nat, +q: Nat, +x: Nat,
           same: {Nat.add(r,B.shift(k,q)) == Nat.add(r,Nat.mul(x,Z.weight(k))) : Nat}) ->
  {q == x : Nat}:
  +a = B.shift(k,q)
  +b = Nat.mul(x,Z.weight(k))
  %unshift(k,q) : {_ == x : Nat}
  %unshift(k,x) : {B.high(k,a) == _ : Nat}
  %Equal.sym(Nat,B.shift(k,x),b,product(k,x)) : {B.high(k,a) == B.high(k,_) : Nat}
  %L.cancel(r,a) : {B.high(k,_) == B.high(k,b) : Nat}
  %L.cancel(r,b) : {B.high(k,Nat.sub(Nat.add(r,a),r)) == B.high(k,_) : Nat}
  %same : {B.high(k,Nat.sub(Nat.add(r,a),r)) == B.high(k,Nat.sub(_,r)) : Nat}
  {==}

# The optimizer can replace division by 2^k with a logical shift.
def Power(+k: Nat, +limit: Nat, +x: Nat) -> Type:
  {D.Nonnegative{B.high(k,x)} ==
   D.source(False{},False{},limit,False{},False{},x,Z.weight(k)) : D.Answer}

def total(+x: Nat, +m: Nat,
          h: {x == D.total(m,Nat.div(x,1n+m),Nat.mod(x,1n+m)) : Nat} &
             Z.Below(Nat.mod(x,1n+m),1n+m)) ->
  {x == D.total(m,Nat.div(x,1n+m),Nat.mod(x,1n+m)) : Nat}:
  (eq,_) = h
  eq

def power(+k: Nat, +limit: Nat, +x: Nat) -> Power(k,limit,x):
  +w = Z.weight(k)
  +q = Nat.div(x,w)
  +r = Nat.mod(x,w)
  eq = total(x,Z.mask(k),D.magnitude(x,Z.mask(k)))
  %unique(k,r,B.high(k,x),q,
    %Equal.sym(Nat,r,B.low(k,x),H.low(k,x)) : {Nat.add(_,B.shift(k,B.high(k,x))) == Nat.add(r,Nat.mul(q,w)) : Nat}
    %Equal.sym(Nat,B.join(k,B.low(k,x),B.high(k,x)),x,H.restore(k,x)) :
      {_ == Nat.add(r,Nat.mul(q,w)) : Nat}
    eq) : {D.Nonnegative{B.high(k,x)} == D.Nonnegative{_} : D.Answer}
  {==}
