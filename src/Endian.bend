import Base
import ./Semantics.bend as S
import ./Bits.bend as B

# Select consecutive input bytes, reverse them for big-endian reads
# and interpret one digit at a time, starting with the low byte.
def prefix(n: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match n xs:
    case 0n _:
      Nil{}
    case 1n+k Nil{}:
      Nil{}
    case 1n+k h <> tail:
      h <> prefix(k, tail)

def reverse(xs: List<&2, Nat>, tail: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      tail
    case h <> t:
      reverse(t, h <> tail)

def magnitude(rest: List<&2, Nat>, first: Nat) -> Nat:
  match rest:
    case Nil{}:
      first
    case h <> t:
      Nat.add(first, B.shift(8n, magnitude(t, h)))

def decode(bytes: List<&2, Nat>) -> Nat:
  match bytes:
    case Nil{}:
      0n
    case h <> t:
      magnitude(t, h)

def number(little: Bool, xs: List<&2, Nat>) -> Nat:
  match little:
    case True{}:
      decode(xs)
    case False{}:
      decode(reverse(xs, Nil{}))

def skip(i: Nat, data: List<&2, Nat>) -> List<&2, Nat>:
  match i data:
    case 0n xs:
      xs
    case 1n+j Nil{}:
      Nil{}
    case 1n+j h <> t:
      skip(j, t)

def answer(flag: Bool, value: Nat) -> S.Atom:
  match flag:
    case True{}:
      S.Pair{S.Word{value}, S.Bit{True{}}}
    case False{}:
      S.Pair{S.Word{0n}, S.Bit{False{}}}

def read(little: Bool, +width: Nat, data: List<&2, Nat>, pos: Nat) -> S.Atom:
  +bytes = prefix(width, skip(pos, data))
  answer(Nat.is_eq(S.count(bytes), width), number(little, bytes))

# Narrow signed values use a sign-extended i32 at the Wasm boundary.
# Keep the original payload and its sign-extension width.
def narrow(width: Nat, value: S.Atom) -> S.Atom:
  match value:
    case S.Pair{S.Word{bits}, S.Bit{ok}}:
      S.Pair{S.Int{width, bits}, S.Bit{ok}}
    case other:
      other

# Implementation-shaped inputs for the regrouping lemmas only. The
# contract above continues to interpret an arbitrary list a byte at a time.
def quad(a: Nat, b: Nat, c: Nat, d: Nat) -> Nat:
  B.join(16n, B.join(8n, a, b), B.join(8n, c, d))

def four_bytes(a: Nat, b: Nat, c: Nat, d: Nat) ->
  {quad(a, b, c, d) == decode([a, b, c, d]) : Nat}:
  B.regroup(8n, 8n, a, b, B.join(8n, c, d))

def eight_bytes(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat) ->
  {B.join(32n, quad(a, b, c, d), quad(e, f, g, h)) == decode([a, b, c, d, e, f, g, h]) : Nat}:
  +high = quad(e, f, g, h)
  %four_bytes(e, f, g, h) :
    {B.join(32n, quad(a, b, c, d), high) == B.join(8n, a, B.join(8n, b, B.join(8n, c, B.join(8n, d, _)))) : Nat}
  %B.regroup(8n, 8n, c, d, high) :
    {B.join(32n, quad(a, b, c, d), high) == B.join(8n, a, B.join(8n, b, _)) : Nat}
  %B.regroup(8n, 8n, a, b, B.join(16n, B.join(8n, c, d), high)) :
    {B.join(32n, quad(a, b, c, d), high) == _ : Nat}
  B.regroup(16n, 16n, B.join(8n, a, b), B.join(8n, c, d), high)
