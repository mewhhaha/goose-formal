import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeText.bend as T
import ./Wasm.bend as W

# The two loops of the byte sponge on the numbers in their locals. Only
# the step of the cursor depends on the policy. Each loop has its own bound
# on the trips. The function alone allows one more than it has bytes, and a
# caller that holds a longer text allows more.
def fits(p: S.Policy, +at: Nat, +by: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(S.Plus{},63n,at,by)
    case S.Modulo{m}: True{}

def held(+xs: List<&2,Nat>, +at: Nat) -> Bool:
  Nat.is_lt(at,S.count(xs))

def place(+at: Nat, +word: Nat, +x: Nat) -> Nat:
  B.word_or(64n,word,B.low(64n,B.shift(at,x)))

def tail(k: Nat, +p: S.Policy, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +word: Nat, +shift: Nat) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),
        S.choose(S.bit(held(xs,at)),S.choose(S.bit(fits(p,at,1n)),
          tail(n,p,xs,s,S.sum(64n,at,1n),place(B.low(6n,shift),word,W.byte(xs,at)),S.sum(64n,shift,8n)),
          S.Fault{}),S.Fault{}),
        S.Good{T.record(T.feed(s,word))})

def finish(+t: Nat, +p: S.Policy, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(at,S.count(xs)))),tail(t,p,xs,s,at,0n,0n),S.Good{T.record(s)})

def every(+xs: List<&2,Nat>, +at: Nat, yes: S.Value) -> S.Value:
  S.choose(S.bit(held(xs,at)),S.choose(S.bit(held(xs,Nat.add(at,1n))),S.choose(S.bit(held(xs,Nat.add(at,2n))),
    S.choose(S.bit(held(xs,Nat.add(at,3n))),S.choose(S.bit(held(xs,Nat.add(at,4n))),S.choose(S.bit(held(xs,Nat.add(at,5n))),
      S.choose(S.bit(held(xs,Nat.add(at,6n))),S.choose(S.bit(held(xs,Nat.add(at,7n))),yes,
        S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{}),S.Fault{})

def eight(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat) -> Nat:
  place(56n,place(48n,place(40n,place(32n,place(24n,place(16n,place(8n,a,b),c),d),e),f),g),h)

def block(+xs: List<&2,Nat>, +at: Nat) -> Nat:
  eight(W.byte(xs,at),W.byte(xs,Nat.add(at,1n)),W.byte(xs,Nat.add(at,2n)),W.byte(xs,Nat.add(at,3n)),
    W.byte(xs,Nat.add(at,4n)),W.byte(xs,Nat.add(at,5n)),W.byte(xs,Nat.add(at,6n)),W.byte(xs,Nat.add(at,7n)))

def blocks(k: Nat, +t: Nat, +p: S.Policy, +xs: List<&2,Nat>, +limit: Nat, +s: T.Sponge, +at: Nat) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.bit(Cmp.is_le(Z.compare(at,limit))),
        every(xs,at,S.choose(S.bit(fits(p,at,8n)),
          blocks(n,t,p,xs,limit,T.feed(s,block(xs,at)),S.sum(64n,at,8n)),S.Fault{})),
        finish(t,p,xs,s,at))

def room(p: S.Policy, +n: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(S.Minus{},63n,n,8n)
    case S.Modulo{m}: True{}

def whole(+t: Nat, +p: S.Policy, +xs: List<&2,Nat>, +s: T.Sponge) -> S.Value:
  +n = S.count(xs)
  S.choose(S.bit(room(p,n)),blocks(t,t,p,xs,S.difference(64n,n,8n),T.feed(s,n),0n),S.Fault{})
