import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Bounds.bend as A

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

# Integers at full ABI width, narrow signed extension, or an exact
# IEEE interchange bit pattern. No host floating arithmetic is needed.
type Format is Data:
  Plain{}
  Signed{width: Nat}
  IEEE{width: Nat}

def typed(form: Format, bits: Nat) -> S.Atom:
  match form:
    case Plain{}:
      S.Word{bits}
    case Signed{w}:
      S.Int{w, bits}
    case IEEE{w}:
      S.Float{w, bits}

def selected(form: Format, +ok: Bool, bits: Nat) -> S.Atom:
  S.Pair{typed(form, Bool.pick(Nat, ok, bits, 0n)), S.Bit{ok}}

def digits(little: Bool, width: Nat, xs: List<&2, Nat>, pos: Nat) -> List<&2, Nat>:
  +bytes = prefix(width, skip(pos, xs))
  Bool.pick(List<&2, Nat>, little, bytes, reverse(bytes, Nil{}))

def fits(width: Nat, xs: List<&2, Nat>, pos: Nat) -> Bool:
  Nat.is_le(Nat.add(width, pos), S.count(xs))

def field(little: Bool, +width: Nat, form: Format, +xs: List<&2, Nat>, +pos: Nat) -> S.Atom:
  selected(form, fits(width, xs, pos), decode(digits(little, width, xs, pos)))

def position(+xs: List<&2, Nat>, i: Nat) -> S.Atom:
  S.Pair{S.View{0n, S.count(xs), xs}, S.Word{i}}

def updated(form: Format, xs: List<&2, Nat>, before: Nat, after: Nat, +ok: Bool, bits: Nat) -> S.Atom:
  S.Pair{selected(form, ok, bits), position(xs, Bool.pick(Nat, ok, after, before))}

def cursor(little: Bool, +width: Nat, form: Format, +xs: List<&2, Nat>, +pos: Nat) -> S.Atom:
  updated(form, xs, pos, Nat.add(width, pos), fits(width, xs, pos),
    decode(digits(little, width, xs, pos)))

def full(k: Nat, xs: List<&2, Nat>) ->
  {Nat.is_eq(S.count(prefix(1n+k, xs)), 1n+k) == Nat.is_le(1n+k, S.count(xs)) : Bool}:
  match k xs:
    case _ Nil{}:
      {==}
    case 0n h <> Nil{}:
      {==}
    case 0n h <> b <> t:
      {==}
    case 1n+j h <> t:
      full(j, t)

# The cursor success test agrees with obtaining a complete positive
# number of bytes, even if the offset is already past the end.
law complete:
  for +k: Nat
  for xs: List<&2, Nat>
  for pos: Nat
  {Nat.is_eq(S.count(prefix(1n+k, skip(pos, xs))), 1n+k) == fits(1n+k, xs, pos) : Bool}

def complete(k, xs, pos):
  match xs pos:
    case Nil{} 1n+i:
      {==}
    case data 0n:
      %Equal.sym(Nat, Nat.add(k, 0n), k, A.right_zero(k)) :
        {Nat.is_eq(S.count(prefix(1n+k, data)), 1n+k) == Nat.is_le(1n+_, S.count(data)) : Bool}
      full(k, data)
    case h <> t 1n+i:
      +i = i
      %Equal.sym(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), A.right_succ(k, i)) :
        {Nat.is_eq(S.count(prefix(1n+k, skip(i, t))), 1n+k) == Nat.is_le(_, S.count(t)) : Bool}
      complete(k, t, i)

# The shared implementation proof reduces each specified byte order to
# these groupings and then uses the arithmetic lemmas above.
def grouped(xs: List<&2, Nat>) -> Nat:
  match xs:
    case a <> b <> c <> d <> Nil{}:
      quad(a, b, c, d)
    case a <> b <> c <> d <> e <> f <> g <> h <> Nil{}:
      B.join(32n, quad(a, b, c, d), quad(e, f, g, h))
    case rest:
      decode(rest)

def regroup(xs: List<&2, Nat>) -> {grouped(xs) == decode(xs) : Nat}:
  match xs:
    case a <> b <> c <> d <> Nil{}:
      four_bytes(a, b, c, d)
    case a <> b <> c <> d <> e <> f <> g <> h <> Nil{}:
      eight_bytes(a, b, c, d, e, f, g, h)
    case Nil{}:
      {==}
    case a <> Nil{}:
      {==}
    case a <> b <> Nil{}:
      {==}
    case a <> b <> c <> Nil{}:
      {==}
    case a <> b <> c <> d <> e <> Nil{}:
      {==}
    case a <> b <> c <> d <> e <> f <> Nil{}:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> Nil{}:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> i <> t:
      {==}
