import Base
import ./Bits.bend as B
import ./CacheRound.bend as C
import ./Semantics.bend as S

# The sponge holds four words and the number of words it has absorbed.
type Sponge is Data:
  Lanes{a: Nat, b: Nat, c: Nat, d: Nat, words: Nat}

def absorbed(lanes: C.Lanes, words: Nat, v: Nat) -> Sponge:
  match lanes:
    case C.Four{a,b,c,d}: Lanes{B.exclusive(64n,a,v),b,c,d,S.sum(64n,words,1n)}

def feed(s: Sponge, +v: Nat) -> Sponge:
  match s:
    case Lanes{a,b,c,d,words}: absorbed(C.round(a,b,c,B.exclusive(64n,d,v)),words,v)

# Put each byte in its place, starting from the lowest.
def gather(xs: List<&2,Nat>, +at: Nat, word: Nat) -> Nat:
  match xs:
    case Nil{}: word
    case x <> rest: gather(rest,8n+at,B.word_or(64n,word,B.low(64n,B.shift(at,x))))

def little(xs: List<&2,Nat>) -> Nat:
  gather(xs,0n,0n)

# Absorb every full block of eight bytes, then the bytes that are left.
# Nothing more is absorbed when none are left.
def blocks(xs: List<&2,Nat>, s: Sponge) -> Sponge:
  match xs:
    case a <> b <> c <> d <> e <> f <> g <> h <> rest: blocks(rest,feed(s,little([a,b,c,d,e,f,g,h])))
    case Nil{}: s
    case x <> rest: feed(s,little(x <> rest))

def bytes(+xs: List<&2,Nat>, s: Sponge) -> Sponge:
  blocks(xs,feed(s,S.count(xs)))

def record(s: Sponge) -> S.Atom:
  match s:
    case Lanes{a,b,c,d,words}:
      S.Field{0n,S.Word{a},S.Field{1n,S.Word{b},S.Field{2n,S.Word{c},S.Field{3n,S.Word{d},
        S.Field{4n,S.Word{words},S.EmptyRecord{}}}}}}
