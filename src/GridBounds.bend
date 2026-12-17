import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./Grid.bend as G
import ./FloatFold.bend as F

# In units of the spacing at a target rank, the exact magnitude is
# n/d. The first rounding returns y on a grid with 2*k points per
# target step. Compare both against rank + 1/2 by clearing denominators.
def Exact(+n: Nat,+k: Nat) -> Nat:
  Nat.mul(G.pair(n),k)

def Half(+rank: Nat,+d: Nat,+k: Nat) -> Nat:
  Nat.mul(Nat.mul(1n+G.pair(rank),d),k)

def Fine(+n: Nat,+d: Nat,+k: Nat,+y: Nat) -> Type:
  G.Near(Exact(n,k),Nat.mul(y,d),d)

def Agrees(+n: Nat,+d: Nat,+rank: Nat,+k: Nat,+y: Nat,+odd: Bool) -> Type:
  G.Choice(Exact(n,k),Nat.mul(y,d),Half(rank,d,k),odd)

def small(+n: Nat,+d: Nat,+rank: Nat,+k: Nat,+y: Nat,+odd: Bool,
          steps: G.Le(2n,k), little: G.Le(G.pair(G.pair(n)),d), near: Fine(n,d,k,y)) ->
    Agrees(n,d,rank,k,y,odd):
  match k:
    case 0n: match steps:
    case 1n+0n: match steps:
    case 1n+1n+e:
      G.tiny(G.pair(n),G.pair(rank),d,e,y,odd,little,near)

def enough(+n: Nat,+d: Nat,+rank: Nat,+k: Nat,+y: Nat,+odd: Bool,
           fit: G.Le(d,k), near: Fine(n,d,k,y)) ->
    Agrees(n,d,rank,k,y,odd):
  +a = G.pair(n)
  +r = Nat.add(1n,G.pair(rank))
  +b = Nat.mul(r,d)
  G.around(Nat.cmp(a,b),a,r,d,k,y,odd,fit,G.compare(a,b),near)

def four(+n: Nat) -> Nat:
  G.pair(G.pair(n))

def paired(+a: Nat,+b: Nat,p: G.Le(a,b) & G.Le(a,b)) -> G.Le(G.pair(a),G.pair(b)):
  (first,second) = p
  G.total(a,a,b,b,first,second)

def doubled(+a: Nat,+b: Nat,p: G.Le(a,b)) -> G.Le(G.pair(a),G.pair(b)):
  paired(a,b,F.repeat(a,1n+b,p))

def quadrupled(+a: Nat,+b: Nat,p: G.Le(a,b)) -> G.Le(four(a),four(b)):
  doubled(G.pair(a),G.pair(b),doubled(a,b,p))

def above(+n: Nat,+k: Nat,fit: G.Le(four(n),k)) -> G.Le(n,k):
  le = G.chain(n,G.pair(n),four(n),F.smaller(n,n),F.smaller(G.pair(n),G.pair(n)))
  G.chain(n,four(n),k,le,fit)

# Either scaling left the denominator small, or n is the original
# significand and d may be large. In the latter case split at 4*n.
def scaled_down(+s: Cmp,+n: Nat,+d: Nat,+rank: Nat,+k: Nat,+y: Nat,+odd: Bool,
                fit: G.Le(four(n),k), steps: G.Le(2n,k),
                order: G.Order(s,d,four(n)), near: Fine(n,d,k,y)) ->
    Agrees(n,d,rank,k,y,odd):
  match s:
    case LT{}:
      enough(n,d,rank,k,y,odd,G.chain(d,four(n),k,F.relax(d,four(n),order),fit),near)
    case EQ{}:
      enough(n,d,rank,k,y,odd,
        %Equal.sym(Nat,d,four(n),order) : G.Le(_,k)
        fit,near)
    case GT{}:
      small(n,d,rank,k,y,odd,steps,F.relax(four(n),d,order),near)

# Cancel equal powers of two before scaling. When a <= b the remaining
# exponent on the numerator is zero. When b <= a it is zero on d.
def scaled(a: Nat,b: Nat,+n: Nat) -> Nat:
  match a b:
    case 0n _: n
    case 1n+i 0n: B.shift(1n+i,n)
    case 1n+i 1n+j: scaled(i,j,n)

def divide(+a: Nat,+b: Nat,+n: Nat,+d: Nat,+rank: Nat,+k: Nat,+y: Nat,+odd: Bool,
           numerator: G.Le(four(n),k), denominator: G.Le(d,k), steps: G.Le(2n,k),
           near: Fine(scaled(a,b,n),scaled(b,a,d),k,y)) ->
    Agrees(scaled(a,b,n),scaled(b,a,d),rank,k,y,odd):
  match a b:
    case 0n 0n: enough(n,d,rank,k,y,odd,denominator,near)
    case 1n+i 0n: enough(B.shift(1n+i,n),d,rank,k,y,odd,denominator,near)
    case 0n 1n+j:
      +v = B.shift(1n+j,d)
      scaled_down(Nat.cmp(v,four(n)),n,v,rank,k,y,odd,numerator,steps,G.compare(v,four(n)),near)
    case 1n+i 1n+j: divide(i,j,n,d,rank,k,y,odd,numerator,denominator,steps,near)

def two(+n: Nat) -> {G.pair(n) == Z.twice(n) : Nat}:
  %Equal.sym(Nat,Nat.mul(n,2n),Nat.mul(2n,n),G.exchange(n,2n)) :
    {G.pair(n) == _ : Nat}
  %Equal.sym(Nat,Nat.add(n,0n),n,A.right_zero(n)) :
    {G.pair(n) == Nat.add(n,_) : Nat}
  {==}

def next_power(+w: Nat) -> {G.pair(Z.weight(w)) == Z.weight(1n+w) : Nat}:
  %two(Z.mask(w)) : {G.pair(Z.weight(w)) == 1n+1n+_ : Nat}
  %A.right_succ(Z.mask(w),Z.mask(w)) :
    {G.pair(Z.weight(w)) == 1n+_ : Nat}
  {==}

def wider(+w: Nat) -> {four(Z.weight(w)) == Z.weight(1n+1n+w) : Nat}:
  %next_power(1n+w) : {four(Z.weight(w)) == _ : Nat}
  %next_power(w) : {four(Z.weight(w)) == G.pair(_) : Nat}
  {==}

def expands(n: Nat,+x: Nat) -> G.Le(x,B.shift(n,x)):
  match n:
    case 0n: F.self(x)
    case 1n+i:
      +i = i
      +q = B.shift(i,x)
      %two(q) : G.Le(x,_)
      G.chain(x,q,G.pair(q),expands(i,x),F.smaller(q,q))

def significand(+width: Nat, exponent: Nat, fraction: Nat) -> Nat:
  match exponent:
    case 0n: fraction
    case 1n+_: Nat.add(Z.weight(width),fraction)

def effective(exponent: Nat) -> Nat:
  match exponent:
    case 0n: 1n
    case 1n+i: 1n+i

def magnitude(+w: Nat,+e: Nat,+f: Nat,valid: Z.Below(f,Z.weight(w))) ->
    G.Le(significand(w,e,f),Z.weight(1n+w)):
  match e:
    case 0n:
      +base = Z.weight(w)
      %next_power(w) : G.Le(f,_)
      G.chain(f,base,G.pair(base),F.relax(f,base,valid),F.smaller(base,base))
    case 1n+_:
      +base = Z.weight(w)
      %next_power(w) : G.Le(Nat.add(base,f),_)
      G.left(base,f,base,F.relax(f,base,valid))

# A fine grid has at least 2^(w+4) points in a target unit. For
# binary32 this asks for 27 bits, leaving two bits of slack within
# the 53-bit binary64 significand for a normal quotient.
def unit(+w: Nat,+extra: Nat) -> Nat:
  B.shift(extra,Z.weight(1n+1n+1n+w))

def bound(+w: Nat,+e: Nat,+f: Nat,+extra: Nat,valid: Z.Below(f,Z.weight(w))) ->
    G.Le(four(significand(w,e,f)),unit(w,extra)):
  +x = significand(w,e,f)
  +base = Z.weight(1n+w)
  +k = Z.weight(1n+1n+1n+w)
  G.chain(four(x),k,unit(w,extra),
    %wider(1n+w) : G.Le(four(x),_)
    quadrupled(x,base,magnitude(w,e,f,valid)),expands(extra,k))

def space(+w: Nat,+extra: Nat) -> G.Le(2n,unit(w,extra)):
  +k = Z.weight(1n+1n+1n+w)
  G.chain(2n,k,unit(w,extra),Unit{},expands(extra,k))
