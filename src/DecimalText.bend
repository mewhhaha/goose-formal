import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# Unsigned decimal text, read from the front of a byte list. The value is
# an ordinary natural number and must stay below 2^63.
def digit(+x: Nat) -> Bool:
  Bool.and(Nat.is_ge(x,48n),Nat.is_le(x,57n))

def append(n: Nat, x: Nat) -> Nat:
  Nat.add(Nat.mul(n,10n),Nat.sub(x,48n))

# The value, whether it was read, and the position of the next byte.
def answer(+n: Nat, +ok: Bool, +at: Nat) -> S.Atom:
  S.Pair{S.Pair{S.Word{Bool.pick(Nat,ok,n,0n)},S.Bit{ok}},S.Word{at}}

# Take digits while they last. A digit that would make the value too large
# is not consumed, and neither is the first byte that is not a digit.
# Text without any digit is a failure, not a zero.
def number(xs: List<&2,Nat>, +n: Nat, +at: Nat, +some: Bool) -> S.Atom:
  match xs:
    case Nil{}:
      answer(n,some,at)
    case +x <> rest:
      +next = append(n,x)
      Bool.pick(S.Atom,digit(x),
        Bool.pick(S.Atom,Z.high(63n,next),answer(0n,False{},at),number(rest,next,1n+at,True{})),
        answer(n,some,at))

def drop(n: Nat, xs: List<&2,Nat>) -> List<&2,Nat>:
  match n xs:
    case 0n _: xs
    case 1n+i Nil{}: Nil{}
    case 1n+i x <> rest: drop(i,rest)

# Text that must consist of digits only, with the same range check. The
# value read so far is returned even where the text goes on.
def result(+n: Nat, +ok: Bool, +all: Bool) -> S.Atom:
  S.Pair{S.Word{Bool.pick(Nat,ok,n,0n)},S.Bit{Bool.and(ok,all)}}

def whole(xs: List<&2,Nat>, +n: Nat, +some: Bool) -> S.Atom:
  match xs:
    case Nil{}:
      result(n,some,True{})
    case +x <> rest:
      +next = append(n,x)
      Bool.pick(S.Atom,digit(x),
        Bool.pick(S.Atom,Z.high(63n,next),result(0n,False{},False{}),whole(rest,next,True{})),
        result(n,some,False{}))

# The length is compared as a signed word, so a logical length of 2^63
# or more reads as an empty text.
def signed(+xs: List<&2,Nat>) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.compare(0n,S.count(xs))),xs,Nil{})
