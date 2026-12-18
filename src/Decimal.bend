import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Division.bend as D
import ./Grid.bend as G
import ./Threshold.bend as T
import ./Positive.bend as P
import ./Shift.bend as H
import ./Residue.bend as R
import ./Unsigned.bend as U

# Drop equal leading blocks on both sides of a strict comparison.
def drop(n: Nat,+x: Nat,+y: Nat,p: Z.Below(Nat.add(n,x),Nat.add(n,y))) ->
  Z.Below(x,y):
  match n:
    case 0n: p
    case 1n+k: drop(k,x,y,p)

def blocks(+m: Nat,+x: Nat,+y: Nat,p: Z.Below(Nat.mul(x,1n+m),Nat.mul(y,1n+m))) ->
  Z.Below(x,y):
  match x y:
    case 0n 0n: p
    case 1n+i 0n: p
    case 0n 1n+j: Unit{}
    case 1n++i 1n++j:
      blocks(m,i,j,drop(1n+m,Nat.mul(i,1n+m),Nat.mul(j,1n+m),p))

def places(+m: Nat,+n: Nat,+x: Nat,+q: Nat,+r: Nat,
           small: Z.Below(x,Nat.mul(n,1n+m)),
           split: {x == D.total(m,q,r) : Nat} & Z.Below(r,1n+m)) ->
  Z.Below(q,n) & Z.Below(r,1n+m):
  (eq,rest) = split
  +limit = Nat.mul(n,1n+m)
  (blocks(m,q,n,A.second_addend(r,Nat.mul(q,1n+m),limit,
     %eq : Z.Below(_,limit)
     small)), rest)

# In any radix d = m+1, the quotient and remainder of a number below
# d*d are both single digits. Positivity is in the divisor's type.
law two:
  for +m: Nat
  for +x: Nat
  for small: Z.Below(x,Nat.mul(1n+m,1n+m))
  Z.Below(Nat.div(x,1n+m),1n+m) & Z.Below(Nat.mod(x,1n+m),1n+m)

def two(m,x,small):
  +m = m
  +x = x
  places(m,1n+m,x,Nat.div(x,1n+m),Nat.mod(x,1n+m),small,D.magnitude(x,m))

def low(+n: Nat,+x: Nat,fit: Z.Below(x,Z.weight(n))) ->
  {B.low(n,x) == x : Nat}:
  %H.low(n,x) : {_ == x : Nat}
  R.exact(Z.mask(n),x,fit)

def truncate(+n: Nat,+extra: Nat,+x: Nat,fit: Z.Below(x,Z.weight(n))) ->
  {B.low(Nat.add(extra,n),x) == x : Nat}:
  low(Nat.add(extra,n),x,P.widen(extra,n,x,fit))

def narrow(+x: Nat,fit: Z.Below(x,Z.weight(8n)) & Z.Below(x,Z.weight(8n))) ->
  {B.low(8n,B.low(32n,x)) == x : Nat}:
  (p,q) = fit
  %Equal.sym(Nat,B.low(32n,x),x,truncate(8n,24n,x,p)) : {B.low(8n,_) == x : Nat}
  low(8n,x,q)

def byte(+x: Nat,fit: Z.Below(x,Z.weight(8n))) ->
  {S.apply(~S.checked_narrow,S.word(8n),S.word(x)) == S.word(x) : S.Value}:
  %Equal.sym(Bool,Bool.not(Z.high(8n,x)),Nat.is_lt(x,Z.weight(8n)),Z.within(8n,x)) :
    {S.within(_,S.word(x)) == S.word(x) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(x,Z.weight(8n)),True{},R.smaller(x,Z.weight(8n),fit)) :
    {S.within(_,S.word(x)) == S.word(x) : S.Value}
  {==}

def small(+x: Nat,p: Z.Below(x,58n)) -> Z.Below(x,Z.weight(8n)):
  T.grow(x,58n,Z.weight(8n),p,Unit{})

def ascii(+x: Nat,p: Z.Below(x,10n)) -> Z.Below(Nat.add(48n,x),58n):
  A.offset_below(48n,x,10n,p)

def pair(+x: Nat,+y: Nat,p: Z.Below(x,10n),q: Z.Below(y,10n)) ->
  Z.Below(Nat.add(x,y),58n):
  T.grow(Nat.add(x,y),19n,58n,G.total(x,y,9n,9n,p,q),Unit{})

# Keep both widths abstract until the bound has been transported.
def add_exact(+k: Nat,+extra: Nat,+x: Nat,+y: Nat,
              p: Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.calculate_at(Nat.add(extra,k),S.Plus{},False{},S.Exact{},S.word(x),S.word(y)) ==
   S.word(Nat.add(x,y)) : S.Value}:
  +n = Nat.add(extra,k)
  P.exact(n,x,y,C.twice(Nat.add(x,y),Z.weight(n),P.widen(extra,k,Nat.add(x,y),p)))

def add_word(+k: Nat,+extra: Nat,+x: Nat,+y: Nat,p: Z.Below(Nat.add(x,y),Z.weight(k))) ->
  {S.sum(Nat.add(extra,k),x,y) == Nat.add(x,y) : Nat}:
  P.residue(Nat.add(extra,k),x,y,P.widen(extra,k,Nat.add(x,y),p))

def add(+policy: S.Policy,+x: Nat,+y: Nat,p: Z.Below(Nat.add(x,y),Z.weight(8n))) ->
  {S.calculate(S.Plus{},False{},policy,S.word(x),S.word(y)) == S.word(Nat.add(x,y)) : S.Value}:
  match policy:
    case S.Exact{}: add_exact(8n,55n,x,y,p)
    case S.Modulo{m}:
      %Equal.sym(Nat,S.sum(64n,x,y),Nat.add(x,y),add_word(8n,56n,x,y,p)) :
        {S.word(_) == S.word(Nat.add(x,y)) : S.Value}
      {==}

def cast(checked: Bool,v: S.Value) -> S.Value:
  match checked:
    case True{}: S.apply(~S.checked_narrow,S.word(8n),v)
    case False{}: v

def store(narrowed: Bool,x: Nat) -> S.Value:
  match narrowed:
    case True{}: S.word(B.low(8n,B.low(32n,x)))
    case False{}: S.word(x)

def source(+check: Bool,+x: Nat,p: Z.Below(x,Z.weight(8n))) ->
  {cast(check,S.word(x)) == S.word(x) : S.Value}:
  match check:
    case True{}: byte(x,p)
    case False{}: {==}

def target(+check: Bool,+x: Nat,p: Z.Below(x,Z.weight(8n))) ->
  {store(check,x) == S.word(x) : S.Value}:
  match check:
    case True{}:
      %Equal.sym(Nat,B.low(8n,B.low(32n,x)),x,narrow(x,C.twice(x,Z.weight(8n),p))) :
        {S.word(_) == S.word(x) : S.Value}
      {==}
    case False{}: {==}

def Joint(+a: S.Value,+b: S.Value,+n: Nat) -> Type:
  {a == S.word(n) : S.Value} & {b == S.word(n) : S.Value}

def checked(+policy: S.Policy,+check: Bool,+write: Bool,+x: Nat,+y: Nat,
            fit: Z.Below(Nat.add(x,y),Z.weight(8n)) & Z.Below(Nat.add(x,y),Z.weight(8n)),
            more: Z.Below(Nat.add(x,y),Z.weight(8n)) & Z.Below(Nat.add(x,y),Z.weight(8n))) ->
  Joint(cast(check,S.calculate(S.Plus{},False{},policy,S.word(x),S.word(y))),
        store(write,S.sum(64n,x,y)),Nat.add(x,y)):
  (p,q) = fit
  (r,s) = more
  +n = Nat.add(x,y)
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},policy,S.word(x),S.word(y)),S.word(n),add(policy,x,y,p)) :
    Joint(cast(check,_),store(write,S.sum(64n,x,y)),n)
  %Equal.sym(Nat,S.sum(64n,x,y),n,add_word(8n,56n,x,y,r)) :
    Joint(cast(check,S.word(n)),store(write,_),n)
  (source(check,n,q),target(write,n,s))

def digits(+policy: S.Policy,+check: Bool,+write: Bool,+x: Nat,+y: Nat,
           fit: Z.Below(Nat.add(x,y),58n) & Z.Below(Nat.add(x,y),58n)) ->
  Joint(cast(check,S.calculate(S.Plus{},False{},policy,S.word(x),S.word(y))),
        store(write,S.sum(64n,x,y)),Nat.add(x,y)):
  (p,q) = fit
  +n = Nat.add(x,y)
  checked(policy,check,write,x,y,
    C.twice(n,Z.weight(8n),small(n,p)),C.twice(n,Z.weight(8n),small(n,q)))
