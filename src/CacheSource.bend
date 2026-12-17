import Base
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./Bits.bend as B

def state(a: Nat,b: Nat,c: Nat,d: Nat,e: S.Atom) -> S.Value:
  S.Good{C.state(C.Four{a,b,c,d},e)}

def middle(a: Nat,+b: Nat,c: Nat,+d: Nat,e: S.Atom) -> S.Value:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  state(C.rotate(ab,32n,32n),B.exclusive(64n,C.rotate(b,13n,51n),ab),
    cd,B.exclusive(64n,C.rotate(d,16n,48n),cd),e)
