import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./DecimalLoop.bend as D
import ./RootNumber.bend as R
import ./Residue.bend as Q
import ./Grid.bend as G
import ./Decimal.bend as B
import ./DecimalCapacity.bend as K
import ./Division.bend as V
import ./Positive.bend as P
import ./Edges.bend as E
import ./FloatFold.bend as F
import ./Arithmetic.bend as A
import ./Complement.bend as C

# For k low bits, require lo < 2^k. A negative word represents lo - 2^k.
# At k = 63 the minimum has magnitude 2^63 in Nat. Keep k symbolic
# during arithmetic to avoid expanding the endpoint in unary.
def magnitude(k: Nat,x: Z.Signed) -> Nat:
  match x:
    case Z.Nonnegative{lo}: lo
    case Z.Negative{lo}: Nat.sub(Z.weight(k),lo)

# Supply the unsigned text function. Zero needs neither a sign nor a call.
def render(emit: Nat -> List<&2,Nat>,k: Nat,prefix: List<&2,Nat>,x: Z.Signed) -> List<&2,Nat>:
  match x:
    case Z.Nonnegative{0n}: S.concat(prefix,[48n])
    case Z.Nonnegative{1n+n}: S.concat(prefix,emit(1n+n))
    case Z.Negative{lo}: S.concat(prefix,45n <> emit(magnitude(k,Z.Negative{lo})))

# The unsigned premise reuses the independent left-to-right decimal
# reading relation. Lead at accumulator zero requires a nonzero first digit.
def Digits(n: Nat,+ds: List<&2,Nat>) -> Type:
  D.Lead(0n,ds) & D.Reads(0n,ds,n)

def Zero(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Type:
  D.Reads(0n,[48n],0n) &
  {render(emit,k,prefix,Z.Nonnegative{0n}) == S.concat(prefix,[48n]) : List<&2,Nat>}

def zero(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Zero(k,emit,prefix):
  ((Unit{},(Unit{},{==})),{==})

def positive(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>,+n: Nat,
             digits: Digits(1n+n,emit(1n+n))) ->
  Digits(magnitude(k,Z.Nonnegative{1n+n}),emit(1n+n)) &
  {render(emit,k,prefix,Z.Nonnegative{1n+n}) == S.concat(prefix,emit(1n+n)) : List<&2,Nat>}:
  (digits,{==})

# The low-bit bound rules out negative zero, including when lo is maximal.
def nonzero(+m: Nat,+lo: Nat,fit: Z.Below(lo,1n+m)) ->
  Z.Below(0n,Nat.sub(1n+m,lo)):
  %Equal.sym(Nat,Nat.sub(1n+m,lo),1n+Nat.sub(m,lo),R.next(m,lo,fit)) :
    Z.Below(0n,_)
  Unit{}

def negative(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>,+lo: Nat,
             fit: Z.Below(lo,Z.weight(k)),
             digits: Digits(Nat.sub(Z.weight(k),lo),emit(Nat.sub(Z.weight(k),lo)))) ->
  Z.Below(0n,magnitude(k,Z.Negative{lo})) &
  Digits(magnitude(k,Z.Negative{lo}),emit(magnitude(k,Z.Negative{lo}))) &
  {render(emit,k,prefix,Z.Negative{lo}) == S.concat(prefix,45n <> emit(Nat.sub(Z.weight(k),lo))) : List<&2,Nat>}:
  (nonzero(Z.mask(k),lo,fit),(digits,{==}))

# Check the exact sign and magnitude argument at both endpoints for
# every text function, independently of any digit-correctness premise.
def Minimum(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Type:
  Z.Below(0n,Z.weight(k)) &
  {render(emit,k,prefix,Z.Negative{0n}) == S.concat(prefix,45n <> emit(Z.weight(k))) : List<&2,Nat>}

def minimum(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Minimum(k,emit,prefix):
  (Unit{},{==})

def Maximum(+k: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Type:
  Z.Below(Z.mask(k),Z.weight(k)) &
  {render(emit,k,prefix,Z.Nonnegative{Z.mask(k)}) == S.concat(prefix,emit(Z.mask(k))) : List<&2,Nat>}

def maximum(+w: Nat,emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Maximum(1n+w,emit,prefix):
  (Q.self(Z.mask(1n+w)),{==})

def zero64(emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Zero(63n,emit,prefix):
  zero(63n,emit,prefix)

def minimum64(emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Minimum(63n,emit,prefix):
  minimum(63n,emit,prefix)

def maximum64(emit: Nat -> List<&2,Nat>,+prefix: List<&2,Nat>) -> Maximum(63n,emit,prefix):
  maximum(62n,emit,prefix)

# Pure text only. Work from the low digit up, prepending to the suffix.
# The out-of-places branch is impossible under the bound in collect.
def gather(k: Nat,x: Nat,zs: List<&2,Nat>) -> List<&2,Nat>:
  match k x:
    case _ 0n: zs
    case 0n 1n+y: []
    case 1n+j 1n++y:
      gather(j,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)

def quotient(+q: Nat,+limit: Nat,+r: Nat,split: Z.Below(q,limit) & Z.Below(r,10n)) -> Z.Below(q,limit):
  (small,fit) = split
  small

# Reuse the scratch proof's digit step and its independent reading relation.
def collect(+k: Nat,+x: Nat,+zs: List<&2,Nat>,+total: Nat,
            bound: Z.Below(x,K.power(k,10n)),inv: D.Invariant(k,x,zs,20n,total)) ->
  Digits(total,gather(k,x,zs)):
  match k x:
    case _ 0n:
      (length,digits) = inv
      digits
    case 0n 1n++y: G.absurd(Digits(total,[]),G.never(y,bound))
    case 1n++j 1n++y:
      +q = Nat.div(1n+y,10n)
      +r = Nat.mod(1n+y,10n)
      collect(j,q,Nat.add(48n,r) <> zs,total,
              quotient(q,K.power(j,10n),r,B.places(9n,K.power(j,10n),1n+y,q,r,bound,V.magnitude(1n+y,9n))),
              D.rotate(j,y,q,r,zs,20n,total,inv,V.magnitude(1n+y,9n)))

def emit(n: Nat) -> List<&2,Nat>:
  gather(20n,n,[])

# Lead excludes zero. The signed zero branch emits ASCII 0 separately.
def unsigned(+n: Nat,pos: Z.Below(0n,n),fit: Z.Below(n,Z.weight(64n))) ->
  Digits(n,emit(n)):
  match n:
    case 0n: match pos:
    case 1n++y:
      collect(20n,1n+y,[],1n+y,K.capacity(1n+y,fit),({==},(Unit{},{==})))

def positive64(+prefix: List<&2,Nat>,+y: Nat,fit: Z.Below(1n+y,Z.weight(63n))) ->
  Digits(1n+y,emit(1n+y)) &
  {render(emit,63n,prefix,Z.Nonnegative{1n+y}) == S.concat(prefix,emit(1n+y)) : List<&2,Nat>}:
  positive(63n,emit,prefix,y,unsigned(1n+y,Unit{},P.extend(63n,1n+y,fit)))

# Keep the sign weight symbolic through the upper bound.
def NegativeText(+k: Nat,+lo: Nat,+prefix: List<&2,Nat>) -> Type:
  Z.Below(0n,magnitude(k,Z.Negative{lo})) &
  Digits(magnitude(k,Z.Negative{lo}),emit(magnitude(k,Z.Negative{lo}))) &
  {render(emit,k,prefix,Z.Negative{lo}) ==
   S.concat(prefix,45n <> emit(Nat.sub(Z.weight(k),lo))) : List<&2,Nat>}

def limit(+k: Nat,width: {1n+k == 64n : Nat}) -> Z.Below(Z.weight(k),Z.weight(64n)):
  %width : Z.Below(Z.weight(k),Z.weight(_))
  E.min_fit(k)

def negative_pair(+prefix: List<&2,Nat>,+lo: Nat,+k: Nat,width: {1n+k == 64n : Nat},
                  both: Z.Below(lo,Z.weight(k)) & Z.Below(lo,Z.weight(k))) ->
  NegativeText(k,lo,prefix):
  (fit,small) = both
  +n = Nat.sub(Z.weight(k),lo)
  negative(k,emit,prefix,lo,fit,
    unsigned(n,nonzero(Z.mask(k),lo,small),
      F.strict(n,Z.weight(k),Z.weight(64n),A.remainder(Z.weight(k),lo),limit(k,width))))

def negative64(+prefix: List<&2,Nat>,+lo: Nat,fit: Z.Below(lo,Z.weight(63n))) ->
  NegativeText(63n,lo,prefix):
  negative_pair(prefix,lo,63n,{==},C.twice(lo,Z.weight(63n),fit))
