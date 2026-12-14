import Base
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A

# m is the largest residue. Writing the modulus as 1+m keeps it
# positive even when abstracting over a word width.
def rem(x: Nat, left: Nat, q: Nat, r: Nat) -> Nat:
  Nat.mod.go(Nat.divmod.go(x,left,q,r))

def tick(m: Nat, +r: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_lt(r,m),1n+r,0n)

def same(x: Nat) -> {Nat.is_lt(x,x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+i:
      same(i)

def more(x: Nat, i: Nat) -> {Nat.is_lt(x,Nat.add(x,1n+i)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+j:
      more(j,i)

def increment(+r: Nat, +left: Nat) ->
  {tick(Nat.add(r,1n+left),r) == 1n+r : Nat}:
  %more(r,left) : {tick(Nat.add(r,1n+left),r) == Bool.pick(Nat,_,1n+r,0n) : Nat}
  {==}

def reset(+r: Nat) -> {tick(r,r) == 0n : Nat}:
  %same(r) : {tick(r,r) == Bool.pick(Nat,_,1n+r,0n) : Nat}
  {==}

# The quotient is immaterial. The countdown and the remainder add
# to m at every recursive call of the standard library division.
def advance(+x: Nat, +left: Nat, +q: Nat, +r: Nat) ->
  {rem(1n+x,left,q,r) == tick(Nat.add(r,left),rem(x,left,q,r)) : Nat}:
  match x left:
    case 0n 0n:
      %Equal.sym(Nat,Nat.add(r,0n),r,A.right_zero(r)) : {0n == tick(_,r) : Nat}
      Equal.sym(Nat,tick(r,r),0n,reset(r))
    case 0n 1n+i:
      +i = i
      Equal.sym(Nat,tick(Nat.add(r,1n+i),r),1n+r,increment(r,i))
    case 1n+j 0n:
      +j = j
      %Equal.sym(Nat,Nat.add(r,0n),r,A.right_zero(r)) :
        {rem(1n+j,r,1n+q,0n) == tick(_,rem(j,r,1n+q,0n)) : Nat}
      advance(j,r,1n+q,0n)
    case 1n+j 1n+i:
      +j = j
      +i = i
      %Equal.sym(Nat,Nat.add(r,1n+i),1n+Nat.add(r,i),A.right_succ(r,i)) :
        {rem(1n+j,i,q,1n+r) == tick(_,rem(j,i,q,1n+r)) : Nat}
      advance(j,i,q,1n+r)

def step(+m: Nat, +x: Nat) ->
  {Nat.mod(1n+x,1n+m) == tick(m,Nat.mod(x,1n+m)) : Nat}:
  advance(x,m,0n,0n)

def smaller(x: Nat, y: Nat, proof: Z.Below(x,y)) -> {Nat.is_lt(x,y) == True{} : Bool}:
  match x y:
    case 0n 0n:
      match proof:
    case 1n+i 0n:
      match proof:
    case 0n 1n+j:
      {==}
    case 1n+i 1n+j:
      smaller(i,j,proof)

def below(x: Nat, y: Nat, proof: A.Truth(Nat.is_lt(x,y))) -> Z.Below(x,y):
  match x y:
    case 0n 0n:
      match proof:
    case 1n+i 0n:
      match proof:
    case 0n 1n+j:
      Unit{}
    case 1n+i 1n+j:
      below(i,j,proof)

def chosen(b: Bool, m: Nat, r: Nat, ok: A.Truth(b) -> Z.Below(r,m)) ->
  Z.Below(Bool.pick(Nat,b,1n+r,0n),1n+m):
  match b:
    case True{}:
      ok(Unit{})
    case False{}:
      Unit{}

law fits:
  for +m: Nat
  for +x: Nat
  Z.Below(Nat.mod(x,1n+m),1n+m)

def fits(m,x):
  match x:
    case 0n:
      Unit{}
    case 1n+j:
      +j = j
      +r = Nat.mod(j,1n+m)
      %Equal.sym(Nat,Nat.mod(1n+j,1n+m),tick(m,r),step(m,j)) : Z.Below(_,1n+m)
      chosen(Nat.is_lt(r,m),m,r,p => below(r,m,p))

def partial(+x: Nat, left: Nat, +r: Nat, small: Z.Below(x,1n+left)) ->
  {rem(x,left,0n,r) == Nat.add(x,r) : Nat}:
  match x left:
    case 0n _:
      {==}
    case 1n 0n:
      match small:
    case 2n+i 0n:
      match small:
    case 1n+i 1n+j:
      +i : Nat = i
      %A.right_succ(i,r) : {rem(i,j,0n,1n+r) == _ : Nat}
      partial(i,j,1n+r,small)

law exact:
  for +m: Nat
  for +x: Nat
  for small: Z.Below(x,1n+m)
  {Nat.mod(x,1n+m) == x : Nat}

def exact(m,x,small):
  %A.right_zero(x) : {Nat.mod(x,1n+m) == _ : Nat}
  partial(x,m,0n,small)

def Cong(m: Nat, x: Nat, y: Nat) -> Type:
  {Nat.mod(x,1n+m) == Nat.mod(y,1n+m) : Nat}

def lift(m: Nat, x: Nat, y: Nat, h: {x == y : Nat}) -> Cong(m,x,y):
  %h : Cong(m,x,_)
  {==}

def flip(m: Nat, x: Nat, y: Nat, h: Cong(m,x,y)) -> Cong(m,y,x):
  Equal.sym(Nat,Nat.mod(x,1n+m),Nat.mod(y,1n+m),h)

def join(+m: Nat, x: Nat, y: Nat, z: Nat, p: Cong(m,x,y), q: Cong(m,y,z)) -> Cong(m,x,z):
  Equal.trans(Nat,Nat.mod(x,1n+m),Nat.mod(y,1n+m),Nat.mod(z,1n+m),p,q)

def reduce(+m: Nat, +x: Nat) -> Cong(m,Nat.mod(x,1n+m),x):
  exact(m,Nat.mod(x,1n+m),fits(m,x))

def unique(+m: Nat, +x: Nat, +y: Nat, a: Z.Below(x,1n+m), b: Z.Below(y,1n+m), eq: Cong(m,x,y)) ->
  {x == y : Nat}:
  %exact(m,x,a) : {_ == y : Nat}
  %exact(m,y,b) : {Nat.mod(x,1n+m) == _ : Nat}
  eq

def self(n: Nat) -> Z.Below(n,1n+n):
  match n:
    case 0n:
      Unit{}
    case 1n+i:
      self(i)

def period(+m: Nat) -> Cong(m,1n+m,0n):
  %Equal.sym(Nat,Nat.mod(1n+m,1n+m),tick(m,Nat.mod(m,1n+m)),step(m,m)) : {_ == 0n : Nat}
  %Equal.sym(Nat,Nat.mod(m,1n+m),m,exact(m,m,self(m))) : {tick(m,_) == 0n : Nat}
  reset(m)

def left(+m: Nat, +t: Nat, +x: Nat, +y: Nat, h: Cong(m,x,y)) ->
  Cong(m,Nat.add(t,x),Nat.add(t,y)):
  match t:
    case 0n:
      h
    case 1n+i:
      +i = i
      +a = Nat.add(i,x)
      +b = Nat.add(i,y)
      %Equal.sym(Nat,Nat.mod(1n+a,1n+m),tick(m,Nat.mod(a,1n+m)),step(m,a)) :
        {_ == Nat.mod(1n+b,1n+m) : Nat}
      %Equal.sym(Nat,Nat.mod(1n+b,1n+m),tick(m,Nat.mod(b,1n+m)),step(m,b)) :
        {tick(m,Nat.mod(a,1n+m)) == _ : Nat}
      %left(m,i,x,y,h) : {tick(m,Nat.mod(a,1n+m)) == tick(m,_) : Nat}
      {==}

def right(+m: Nat, +t: Nat, +x: Nat, +y: Nat, h: Cong(m,x,y)) ->
  Cong(m,Nat.add(x,t),Nat.add(y,t)):
  %A.swap(t,x) : Cong(m,_,Nat.add(y,t))
  %A.swap(t,y) : Cong(m,Nat.add(t,x),_)
  left(m,t,x,y,h)

def sum(+m: Nat, +a: Nat, +b: Nat, +x: Nat, +y: Nat, p: Cong(m,a,x), q: Cong(m,b,y)) ->
  Cong(m,Nat.add(a,b),Nat.add(x,y)):
  join(m,Nat.add(a,b),Nat.add(a,y),Nat.add(x,y),left(m,a,b,y,q),right(m,y,a,x,p))

def add_period(+m: Nat, +x: Nat) -> Cong(m,Nat.add(1n+m,x),x):
  right(m,x,1n+m,0n,period(m))

def undo(+m: Nat, +x: Nat) -> Cong(m,Nat.add(m,1n+x),x):
  %Equal.sym(Nat,Nat.add(m,1n+x),1n+Nat.add(m,x),A.right_succ(m,x)) :
    Cong(m,_,x)
  add_period(m,x)

# Cancel the same addend on both sides. A predecessor step is
# addition by m, since m+1 is zero modulo the word size.
def cancel(+m: Nat, t: Nat, +x: Nat, +y: Nat, h: Cong(m,Nat.add(t,x),Nat.add(t,y))) ->
  Cong(m,x,y):
  match t:
    case 0n:
      h
    case 1n+i:
      +i = i
      +a = Nat.add(i,x)
      +b = Nat.add(i,y)
      +p = Nat.add(m,1n+a)
      +q = Nat.add(m,1n+b)
      cancel(m,i,x,y,join(m,a,q,b,
        join(m,a,p,q,flip(m,p,a,undo(m,a)),left(m,m,1n+a,1n+b,h)),undo(m,b)))
