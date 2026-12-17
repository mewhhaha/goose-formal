import Base
import ./Bits.bend as B
import ./Semantics.bend as S

# Four simultaneous output words. Each half of the round uses the
# original pair for its sum, then folds that sum into a rotated lane.
type Lanes is Data:
  Four{a: Nat, b: Nat, c: Nat, d: Nat}

def rotate(+v: Nat,left: Nat,right: Nat) -> Nat:
  B.word_or(64n,B.low(64n,B.shift(left,v)),B.high(right,v))

def second(a: Nat,+b: Nat,c: Nat,+d: Nat) -> Lanes:
  +ad = S.sum(64n,a,d)
  +cb = S.sum(64n,c,b)
  Four{ad,B.exclusive(64n,rotate(b,17n,47n),cb),
    rotate(cb,32n,32n),B.exclusive(64n,rotate(d,21n,43n),ad)}

def round(a: Nat,+b: Nat,c: Nat,+d: Nat) -> Lanes:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  second(rotate(ab,32n,32n),B.exclusive(64n,rotate(b,13n,51n),ab),
    cd,B.exclusive(64n,rotate(d,16n,48n),cd))

def state(lanes: Lanes,last: S.Atom) -> S.Atom:
  match lanes:
    case Four{a,b,c,d}:
      S.Field{0n,S.Word{a},S.Field{1n,S.Word{b},S.Field{2n,S.Word{c},S.Field{3n,S.Word{d},last}}}}

def finish(lanes: Lanes, count: Nat, v: Nat) -> S.Atom:
  match lanes:
    case Four{a,b,c,d}:
      state(Four{B.exclusive(64n,a,v),b,c,d},S.Field{4n,S.Word{S.sum(64n,count,1n)},S.EmptyRecord{}})

def absorb(a: Nat,b: Nat,c: Nat,d: Nat,count: Nat,+v: Nat) -> S.Atom:
  finish(round(a,b,c,B.exclusive(64n,d,v)),count,v)
