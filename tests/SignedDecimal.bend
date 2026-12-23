import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./DecimalLoop.bend as D
import ./RootNumber.bend as R
import ./Residue.bend as Q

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
