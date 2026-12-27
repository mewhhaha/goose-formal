import Base
import ./Bounds.bend as A
import ./DecimalCapacity.bend as K
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# Even the most negative i64 has at most nineteen magnitude digits.
# Cancel the 2^19 common to 2^63 and 10^19. To compare 2^44 with
# 5^19 start with 512 <= 103 * 5. Each group of seven bits and
# three factors of five costs at most three more units of coefficient.
def ratio(+c: Nat,+b: Nat,+e: Nat,p: G.Le(c,b)) ->
  G.Le(Nat.mul(c,Nat.add(e,b)),Nat.mul(Nat.add(e,c),b)):
  %G.exchange(Nat.add(e,b),c) : G.Le(_,Nat.mul(Nat.add(e,c),b))
  %Equal.sym(Nat,Nat.mul(Nat.add(e,b),c),Nat.add(Nat.mul(e,c),Nat.mul(b,c)),G.distribute(e,b,c)) :
    G.Le(_,Nat.mul(Nat.add(e,c),b))
  %Equal.sym(Nat,Nat.mul(Nat.add(e,c),b),Nat.add(Nat.mul(e,b),Nat.mul(c,b)),G.distribute(e,c,b)) :
    G.Le(Nat.add(Nat.mul(e,c),Nat.mul(b,c)),_)
  %G.exchange(c,e) : G.Le(Nat.add(_,Nat.mul(b,c)),Nat.add(Nat.mul(e,b),Nat.mul(c,b)))
  %G.exchange(c,b) : G.Le(Nat.add(Nat.mul(c,e),_),Nat.add(Nat.mul(e,b),Nat.mul(c,b)))
  %G.exchange(b,e) : G.Le(Nat.add(Nat.mul(c,e),Nat.mul(c,b)),Nat.add(_,Nat.mul(c,b)))
  G.right(Nat.mul(c,b),Nat.mul(c,e),Nat.mul(b,e),G.times(c,b,e,p))

def scale(+a: Nat,+c: Nat,+k: Nat,+b: Nat,+e: Nat,p: G.Le(a,Nat.mul(c,k)),q: G.Le(c,b)) ->
  G.Le(Nat.mul(a,Nat.add(e,b)),Nat.mul(Nat.add(e,c),Nat.mul(k,b))):
  +f = Nat.add(e,b)
  +d = Nat.add(e,c)
  G.chain(Nat.mul(a,f),Nat.mul(Nat.mul(c,k),f),Nat.mul(d,Nat.mul(k,b)),
    G.times(a,Nat.mul(c,k),f,p),
    %G.shuffle(c,f,k) : G.Le(_,Nat.mul(d,Nat.mul(k,b)))
    %G.product(d,k,b) : G.Le(Nat.mul(Nat.mul(c,f),k),_)
    %G.shuffle(d,b,k) : G.Le(Nat.mul(Nat.mul(c,f),k),_)
    G.times(Nat.mul(c,f),Nat.mul(d,b),k,ratio(c,b,e,q)))

def step(+w: Nat,+d: Nat,+c: Nat,p: G.Le(Z.weight(w),Nat.mul(c,K.power(d,5n))),q: G.Le(c,125n)) ->
  G.Le(Z.weight(7n+w),Nat.mul(3n+c,K.power(3n+d,5n))):
  %Equal.sym(Nat,Z.weight(7n+w),Nat.mul(Z.weight(w),Z.weight(7n)),K.times2(7n,w)) :
    G.Le(_,Nat.mul(3n+c,K.power(3n+d,5n)))
  %Equal.sym(Nat,K.power(3n+d,5n),Nat.mul(K.power(d,5n),K.power(3n,5n)),K.join(3n,d,5n)) :
    G.Le(Nat.mul(Z.weight(w),Z.weight(7n)),Nat.mul(3n+c,_))
  scale(Z.weight(w),c,K.power(d,5n),125n,3n,p,q)

def five(+w: Nat,+d: Nat,+c: Nat,p: G.Le(Z.weight(w),Nat.mul(c,K.power(d,5n))),
         p0: G.Le(c,125n),p1: G.Le(3n+c,125n),p2: G.Le(6n+c,125n),
         p3: G.Le(9n+c,125n),p4: G.Le(12n+c,125n)) ->
  G.Le(Z.weight(35n+w),Nat.mul(15n+c,K.power(15n+d,5n))):
  step(28n+w,12n+d,12n+c,
    step(21n+w,9n+d,9n+c,
      step(14n+w,6n+d,6n+c,
        step(7n+w,3n+d,3n+c,
          step(w,d,c,p,p0),p1),p2),p3),p4)

def strict(+w: Nat,+d: Nat,+c: Nat,p: G.Le(Z.weight(w),Nat.mul(c,K.power(d,5n))),
           q: Z.Below(c,K.power(3n,5n)),one: G.Le(1n,K.power(d,5n))) ->
  Z.Below(Z.weight(w),K.power(3n+d,5n)):
  +k = K.power(d,5n)
  +b = K.power(3n,5n)
  %Equal.sym(Nat,K.power(3n+d,5n),Nat.mul(k,b),K.join(3n,d,5n)) : Z.Below(Z.weight(w),_)
  %G.exchange(b,k) : Z.Below(Z.weight(w),_)
  F.strict(Z.weight(w),Nat.mul(c,k),Nat.mul(b,k),p,G.gap(c,b,k,1n,q,one))

def combine(+w: Nat,+d: Nat,p: Z.Below(Z.weight(w),K.power(d,5n)),one: G.Le(1n,Z.weight(d))) ->
  Z.Below(Z.weight(Nat.add(d,w)),K.power(d,10n)):
  %Equal.sym(Nat,Z.weight(Nat.add(d,w)),Nat.mul(Z.weight(w),Z.weight(d)),K.times2(d,w)) :
    Z.Below(_,K.power(d,10n))
  %K.split(d) : Z.Below(Nat.mul(Z.weight(w),Z.weight(d)),_)
  G.gap(Z.weight(w),K.power(d,5n),Z.weight(d),1n,p,one)

# Keep the exponents and the product symbolic. In particular no step
# needs to compare 2^63 and 10^19 by reducing them to unary numerals.
def bridge(+w: Nat,+d: Nat,+c: Nat,+bits: Nat,+places: Nat,+x: Nat,
           same: {Nat.add(18n+d,35n+w) == bits : Nat},count: {18n+d == places : Nat},
           small: G.Le(x,Z.weight(bits)),p: G.Le(Z.weight(w),Nat.mul(c,K.power(d,5n))),
           p0: G.Le(c,125n),p1: G.Le(3n+c,125n),p2: G.Le(6n+c,125n),
           p3: G.Le(9n+c,125n),p4: G.Le(12n+c,125n),stop: Z.Below(15n+c,K.power(3n,5n)),
           positive: G.Le(1n,K.power(15n+d,5n)),one: G.Le(1n,Z.weight(18n+d))) ->
  Z.Below(x,K.power(places,10n)):
  F.strict(x,Z.weight(bits),K.power(places,10n),small,
    %same : Z.Below(Z.weight(_),K.power(places,10n))
    %count : Z.Below(Z.weight(Nat.add(18n+d,35n+w)),K.power(_,10n))
    combine(35n+w,18n+d,
      strict(35n+w,15n+d,15n+c,five(w,d,c,p,p0,p1,p2,p3,p4),stop,positive),one))

def enough(+x: Nat,p: G.Le(x,Z.weight(63n))) -> Z.Below(x,K.power(19n,10n)):
  bridge(9n,1n,103n,63n,19n,x,{==},{==},p,Unit{},Unit{},Unit{},Unit{},Unit{},Unit{},Unit{},Unit{},Unit{})

def shorter(+e: Nat,+s: Nat) -> G.Le(Nat.sub(e,s),e):
  match e s:
    case 0n _: Unit{}
    case 1n++i 0n: R.self(i)
    case 1n++i 1n++j: A.weaken(Nat.sub(i,j),1n+i,shorter(i,j))

def deduct(+a: Nat,+b: Nat,+n: Nat,order: G.Le(b,n)) -> G.Le(Nat.sub(Nat.add(b,a),n),a):
  match b n:
    case 0n n: shorter(a,n)
    case 1n++i 0n: G.absurd(G.Le(Nat.sub(Nat.add(1n+i,a),0n),a),G.never(i,order))
    case 1n+i 1n+j: deduct(a,i,j,order)

def magnitude(+k: Nat,+x: Nat,sign: {Z.high(k,x) == True{} : Bool}) ->
  G.Le(S.difference(1n+k,0n,x),Z.weight(k)):
  match x:
    case 0n: Unit{}
    case 1n++y:
      +h = Z.weight(k)
      %O.halves(k) : G.Le(Nat.sub(_,1n+y),h)
      deduct(h,h,1n+y,%sign : O.Half(_,h,1n+y) O.sign(k,1n+y))

def fits(+x: Nat,sign: {Z.high(63n,x) == True{} : Bool}) ->
  Z.Below(S.difference(64n,0n,x),K.power(19n,10n)):
  enough(S.difference(64n,0n,x),magnitude(63n,x,sign))
