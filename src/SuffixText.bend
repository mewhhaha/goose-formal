import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DecimalText.bend as T

def byte(xs: List<&2,Nat>, n: Nat) -> Nat:
  match xs n:
    case Nil{} _: 0n
    case x <> rest 0n: x
    case x <> rest 1n+i: byte(rest,i)

def take(n: Nat, xs: List<&2,Nat>) -> List<&2,Nat>:
  match n xs:
    case 0n _: Nil{}
    case 1n+i Nil{}: Nil{}
    case 1n+i x <> rest: x <> take(i,rest)

def either(+x: Nat, +upper: Nat, +lower: Nat) -> Bool:
  Bool.or(Nat.is_eq(x,upper),Nat.is_eq(x,lower))

# K, M, G and T stand for 2^10, 2^20, 2^30 and 2^40.
def unit(+x: Nat) -> Nat:
  Bool.pick(Nat,either(x,75n,107n),10n,
    Bool.pick(Nat,either(x,77n,109n),20n,
      Bool.pick(Nat,either(x,71n,103n),30n,
        Bool.pick(Nat,either(x,84n,116n),40n,0n))))

# A size is a number with an optional unit letter and an optional B.
# One B or b at the end is ignored.
def plain(+xs: List<&2,Nat>, n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+ +i: Bool.pick(Nat,either(byte(xs,i),66n,98n),i,1n+i)

# The unit letter comes just before it. A shift of zero means no letter.
def shift(+xs: List<&2,Nat>, n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+i: unit(byte(xs,i))

def digits(+n: Nat, +shift: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_eq(shift,0n),n,Nat.sub(n,1n))

def none() -> S.Atom:
  S.Pair{S.Word{0n},S.Bit{False{}}}

# The scaled number must stay below 2^63, so the number itself must stay
# below 2^(63 - shift).
def scaled(r: S.Atom, +shift: Nat) -> S.Atom:
  match r:
    case S.Pair{S.Word{+n},S.Bit{ok}}:
      Bool.pick(S.Atom,Bool.and(ok,Bool.not(Z.high(Nat.sub(63n,shift),n))),
        S.Pair{S.Word{B.shift(shift,n)},S.Bit{True{}}},none())
    case _: none()

def sized(+xs: List<&2,Nat>, +n: Nat, +shift: Nat) -> S.Atom:
  Bool.pick(S.Atom,Bool.or(Nat.is_eq(n,0n),Nat.is_gt(n,18n)),none(),
    scaled(T.whole(take(n,xs),0n,False{}),shift))

def size(+xs: List<&2,Nat>) -> S.Atom:
  +n = plain(xs,S.count(xs))
  +k = shift(xs,n)
  sized(xs,digits(n,k),k)
