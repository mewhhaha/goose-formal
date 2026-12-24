import Base
import ./Bits.bend as B
import ./DecimalCounter.bend as D
import ./DecimalParts.bend as P
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

# The source count faults unless it fits in an i64.
def counted(+fits: Bool,+next: Nat,+xs: List<&2,Nat>,+n: Nat,fit: {B.low(64n,n) == n : Nat},ok: T.Active(S.bit(fits))) ->
  {D.run(S.checked(fits,next),xs,n,L.front(),L.last()) == D.saved(xs,n,next,L.front(),L.last()) : S.Value}:
  match fits:
    case True{}: D.written(xs,n,next,L.front(),L.last(),fit)
    case False{}: match ok:

def L.declare(xs,serial,ok):
  +n = B.low(64n,serial)
  +fits = S.safe(S.Plus{},63n,n,1n)
  counted(fits,S.sum(64n,n,1n),xs,n,P.masked(64n,serial),T.yes(S.bit(fits),ok))

def Safety.total(xs,serial,ok):
  +xs = xs
  +serial = serial
  +n = B.low(64n,serial)
  (S.Pair{S.Word{n},D.body(xs,D.text(L.front(),n,L.last()),S.sum(64n,n,1n))},L.declare(xs,serial,ok))

def Safety.satisfiable():
  (Nil{},(0n,{==}))
