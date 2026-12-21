import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Grid.bend as G
import ./Quotient.bend as Q
import ./Positive.bend as P
import ./Threshold.bend as T

def power(k: Nat,+b: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+j: Nat.mul(power(j,b),b)

def join(+k: Nat,+n: Nat,+b: Nat) ->
  {power(Nat.add(k,n),b) == Nat.mul(power(n,b),power(k,b)) : Nat}:
  match k:
    case 0n:
      %A.right_zero(power(n,b)) : {_ == Nat.mul(power(n,b),1n) : Nat}
      G.exchange(1n,power(n,b))
    case 1n++j:
      %G.product(power(n,b),power(j,b),b) :
        {power(Nat.add(1n+j,n),b) == _ : Nat}
      %join(j,n,b) :
        {power(Nat.add(1n+j,n),b) == Nat.mul(_,b) : Nat}
      {==}

def times2(+k: Nat,+n: Nat) ->
  {Z.weight(Nat.add(k,n)) == Nat.mul(Z.weight(n),Z.weight(k)) : Nat}:
  %Q.product(k,Z.weight(n)) : {Z.weight(Nat.add(k,n)) == _ : Nat}
  Equal.sym(Nat,B.shift(k,Z.weight(n)),Z.weight(Nat.add(k,n)),B.scale_weight(k,n))

def regroup(+a: Nat,+b: Nat) ->
  {Nat.mul(Nat.mul(a,5n),Nat.mul(b,2n)) == Nat.mul(Nat.mul(a,b),10n) : Nat}:
  %G.product(Nat.mul(a,5n),b,2n) : {_ == Nat.mul(Nat.mul(a,b),10n) : Nat}
  %G.shuffle(a,b,5n) : {Nat.mul(_,2n) == Nat.mul(Nat.mul(a,b),10n) : Nat}
  G.product(Nat.mul(a,b),5n,2n)

def split(+d: Nat) ->
  {Nat.mul(power(d,5n),Z.weight(d)) == power(d,10n) : Nat}:
  match d:
    case 0n: {==}
    case 1n++i:
      %split(i) : {Nat.mul(power(1n+i,5n),Z.weight(1n+i)) == Nat.mul(_,10n) : Nat}
      regroup(power(i,5n),Z.weight(i))

# In four places, 2^13 <= 10^4 reduces to 512 <= 625.
def chunk(+d: Nat,+n: Nat,p: G.Le(Z.weight(n),power(d,5n))) ->
  G.Le(Z.weight(Nat.add(d,n)),power(d,10n)):
  %Equal.sym(Nat,Z.weight(Nat.add(d,n)),Nat.mul(Z.weight(n),Z.weight(d)),times2(d,n)) :
    G.Le(_,power(d,10n))
  %split(d) : G.Le(Nat.mul(Z.weight(n),Z.weight(d)),_)
  G.times(Z.weight(n),power(d,5n),Z.weight(d),p)

def scale(+w: Nat,+n: Nat,+k: Nat,+d: Nat,
          p: G.Le(Z.weight(n),power(d,10n)),q: G.Le(Z.weight(w),power(k,10n))) ->
  G.Le(Z.weight(Nat.add(w,n)),power(Nat.add(k,d),10n)):
  +a = Z.weight(n)
  +b = Z.weight(w)
  +c = power(d,10n)
  +e = power(k,10n)
  %Equal.sym(Nat,Z.weight(Nat.add(w,n)),Nat.mul(a,b),times2(w,n)) :
    G.Le(_,power(Nat.add(k,d),10n))
  %Equal.sym(Nat,power(Nat.add(k,d),10n),Nat.mul(c,e),join(k,d,10n)) :
    G.Le(Nat.mul(a,b),_)
  G.chain(Nat.mul(a,b),Nat.mul(c,b),Nat.mul(c,e),G.times(a,c,b,p),
    %G.exchange(b,c) : G.Le(_,Nat.mul(c,e))
    %G.exchange(e,c) : G.Le(Nat.mul(b,c),_)
    G.times(b,e,c,q))

# Keep the chunk widths symbolic when converting the successor to
# a sum. Otherwise the elaborator can expand 2^13 and 10^4 in unary.
def advance(+i: Nat,+bits: Nat,+digits: Nat,
            p: G.Le(Z.weight(Nat.mul(i,bits)),power(Nat.mul(i,digits),10n)),
            q: G.Le(Z.weight(bits),power(digits,10n))) ->
  G.Le(Z.weight(Nat.mul(1n+i,bits)),power(Nat.mul(1n+i,digits),10n)):
  scale(bits,Nat.mul(i,bits),digits,Nat.mul(i,digits),p,q)

def enough(n: Nat) -> G.Le(Z.weight(Nat.mul(n,13n)),power(Nat.mul(n,4n),10n)):
  match n:
    case 0n: Unit{}
    case 1n++i:
      advance(i,13n,4n,enough(i),chunk(4n,9n,Unit{}))

def bridge(+groups: Nat,+w: Nat,+k: Nat,+x: Nat,fit: Z.Below(x,Z.weight(w)),
           width: {Nat.mul(groups,13n) == 1n+w : Nat},
           places: {Nat.mul(groups,4n) == k : Nat}) -> Z.Below(x,power(k,10n)):
  T.grow(x,Z.weight(1n+w),power(k,10n),P.extend(w,x,fit),
    %width : G.Le(Z.weight(_),power(k,10n))
    %places : G.Le(Z.weight(Nat.mul(groups,13n)),power(_,10n))
    enough(groups))

def capacity(+x: Nat, fit: Z.Below(x,Z.weight(64n))) -> Z.Below(x,power(20n,10n)):
  bridge(5n,64n,20n,x,fit,{==},{==})
