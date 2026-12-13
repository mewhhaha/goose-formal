import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Endian.bend as E

type Width is Data:
  One{}
  Two{}
  Four{}
  Eight{}

def bytes(w: Width) -> Nat:
  match w:
    case One{}:
      1n
    case Two{}:
      2n
    case Four{}:
      4n
    case Eight{}:
      8n

def bits(w: Width) -> Nat:
  match w:
    case One{}:
      8n
    case Two{}:
      16n
    case Four{}:
      32n
    case Eight{}:
      64n

def upper(+n: Nat, x: Nat) -> Nat:
  B.low(n, B.high(n, x))

def two(+x: Nat, tail: List<&2, Nat>) -> List<&2, Nat>:
  B.low(8n, x) <> upper(8n, x) <> tail

def four(+x: Nat, tail: List<&2, Nat>) -> List<&2, Nat>:
  two(B.low(16n, x), two(upper(16n, x), tail))

def digits(w: Width, +x: Nat) -> List<&2, Nat>:
  match w:
    case One{}:
      [x]
    case Two{}:
      two(x, Nil{})
    case Four{}:
      four(x, Nil{})
    case Eight{}:
      four(B.low(32n, x), four(upper(32n, x), Nil{}))

def ordered(w: Width, little: Bool, x: Nat) -> List<&2, Nat>:
  +xs = digits(w, x)
  Bool.pick(List<&2, Nat>, little, xs, E.reverse(xs, Nil{}))

def written(w: Width, little: Bool, before: List<&2, Nat>, x: Nat) -> S.Value:
  S.Good{S.Buffer{before, ordered(w, little, x)}}

# Collapse two decoded halves. Both conversions retain exactly n low
# bits, including the conversion after shifting the higher half.
def merge(+n: Nat, +x: Nat, +a: Nat, +b: Nat,
          left: {a == B.low(n, x) : Nat}, right: {b == upper(n, x) : Nat}) ->
  {B.join(n, a, b) == B.low(Nat.add(n, n), x) : Nat}:
  %Equal.sym(Nat, a, B.low(n, x), left) : {B.join(n, _, b) == B.low(Nat.add(n, n), x) : Nat}
  %Equal.sym(Nat, b, upper(n, x), right) : {B.join(n, B.low(n, x), _) == B.low(Nat.add(n, n), x) : Nat}
  B.split(n, n, x)

def reduced(+n: Nat, +x: Nat) -> {B.low(n, B.low(n, x)) == B.low(n, x) : Nat}:
  B.recover(n, B.low(n, x), B.low_fits(n, x))

def pair(+x: Nat) -> Nat:
  B.join(8n, B.low(8n, x), upper(8n, x))

def quad(+x: Nat) -> Nat:
  B.join(16n, pair(B.low(16n, x)), pair(upper(16n, x)))

def pair_ok(+x: Nat) -> {pair(B.low(16n, x)) == B.low(16n, x) : Nat}:
  Equal.trans(Nat, pair(B.low(16n, x)), B.low(16n, B.low(16n, x)), B.low(16n, x),
    B.split(8n, 8n, B.low(16n, x)), reduced(16n, x))

def quad_bits(+x: Nat) -> {quad(x) == B.low(32n, x) : Nat}:
  merge(16n, x, pair(B.low(16n, x)), pair(upper(16n, x)),
    pair_ok(x), pair_ok(B.high(16n, x)))

def quad_ok(+x: Nat) -> {quad(B.low(32n, x)) == B.low(32n, x) : Nat}:
  Equal.trans(Nat, quad(B.low(32n, x)), B.low(32n, B.low(32n, x)), B.low(32n, x),
    quad_bits(B.low(32n, x)), reduced(32n, x))

# The one-byte writer receives an already typed byte. The other writers
# split their inputs and keep the bottom bits of each half.
def single(w: Width) -> Bool:
  match w:
    case One{}:
      True{}
    case _:
      False{}

def payload(+w: Width, +x: Nat) -> Nat:
  Bool.pick(Nat, single(w), x, B.low(bits(w), x))

def grouped(+w: Width, +x: Nat) ->
  {E.grouped(digits(w, x)) == payload(w, x) : Nat}:
  match w:
    case One{}:
      {==}
    case Two{}:
      B.split(8n, 8n, x)
    case Four{}:
      quad_bits(x)
    case Eight{}:
      merge(32n, x, quad(B.low(32n, x)), quad(upper(32n, x)),
        quad_ok(x), quad_ok(B.high(32n, x)))

law reconstruct:
  for +w: Width
  for +x: Nat
  {E.decode(digits(w, x)) == payload(w, x) : Nat}

def reconstruct(w, x):
  %E.regroup(digits(w, x)) : {_ == payload(w, x) : Nat}
  grouped(w, x)

def concat(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case h <> t:
      h <> concat(t, ys)

def after_prefix(xs: List<&2, Nat>, ys: List<&2, Nat>) ->
  {E.skip(S.count(xs), concat(xs, ys)) == ys : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      after_prefix(t, ys)

# Use the independent read specification at the original buffer length.
def readback(w: Width, little: Bool, pos: Nat, result: S.Value) -> S.Value:
  match result:
    case S.Good{S.Buffer{start, suffix}}:
      S.Good{E.read(little, bytes(w), concat(start, suffix), pos)}
    case _:
      S.Fault{}

def complete(+w: Width, +little: Bool, +x: Nat) ->
  {E.answer(Nat.is_eq(S.count(E.prefix(bytes(w), ordered(w, little, x))), bytes(w)),
     E.number(little, E.prefix(bytes(w), ordered(w, little, x)))) ==
   E.answer(True{}, E.decode(digits(w, x))) : S.Atom}:
  match w little:
    case One{} True{}:
      {==}
    case One{} False{}:
      {==}
    case Two{} True{}:
      {==}
    case Two{} False{}:
      {==}
    case Four{} True{}:
      {==}
    case Four{} False{}:
      {==}
    case Eight{} True{}:
      {==}
    case Eight{} False{}:
      {==}

law roundtrip:
  for +w: Width
  for +little: Bool
  for +xs: List<&2, Nat>
  for +x: Nat
  {readback(w, little, S.count(xs), written(w, little, xs, x)) ==
   S.Good{E.answer(True{}, payload(w, x))} : S.Value}

def roundtrip(w, little, xs, x):
  +data = concat(xs, ordered(w, little, x))
  %reconstruct(w, x) : {S.Good{E.read(little, bytes(w), data, S.count(xs))} == S.Good{E.answer(True{}, _)} : S.Value}
  %complete(w, little, x) : {S.Good{E.read(little, bytes(w), data, S.count(xs))} == S.Good{_} : S.Value}
  %after_prefix(xs, ordered(w, little, x)) :
    {S.Good{E.read(little, bytes(w), data, S.count(xs))} ==
     S.Good{E.answer(Nat.is_eq(S.count(E.prefix(bytes(w), _)), bytes(w)),
       E.number(little, E.prefix(bytes(w), _)))} : S.Value}
  {==}

def kept(one: Bool, +n: Nat, +x: Nat, fits: Z.Below(x, Z.weight(n))) ->
  {Bool.pick(Nat, one, x, B.low(n, x)) == x : Nat}:
  match one:
    case True{}:
      {==}
    case False{}:
      B.recover(n, x, fits)

law in_range:
  for +w: Width
  for +x: Nat
  for fits: Z.Below(x, Z.weight(bits(w)))
  {payload(w, x) == x : Nat}

def in_range(w, x, fits):
  kept(single(w), bits(w), x, fits)
