import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Endian.bend as E
import ./Target.bend as Target
import ./LAWS.bend as Laws
import ./PROOF.bend as User
import ./Field.bend as Field

# Observe the emitted load checks and offset additions in evaluation
# order. The kernel checks that the actual W.run reduces to these paths.
def load(+i: Nat, +n: Nat, next: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ge(i, n)), S.Fault{},
    S.choose(S.bit(Nat.is_lt(i, n)), next, S.Fault{}))

def added(i: Nat, n: Nat, next: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_le(i, n)), next, S.Fault{})

def two(+i: Nat, +n: Nat, next: S.Value) -> S.Value:
  +j = Nat.add(i, 1n)
  load(i, n, added(j, n, load(j, n, next)))

def four(+i: Nat, +n: Nat, next: S.Value) -> S.Value:
  +j = Nat.add(i, 2n)
  two(i, n, added(j, n, two(j, n, next)))

def checks(width: Nat, +i: Nat, +n: Nat, next: S.Value) -> S.Value:
  match width:
    case 1n:
      load(i, n, next)
    case 2n:
      two(i, n, next)
    case 4n:
      four(i, n, next)
    case 8n:
      +j = Nat.add(i, 4n)
      four(i, n, added(j, n, four(j, n, next)))
    case _:
      S.Fault{}

def join(+width: Nat, +a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat, Laws.little(), B.join(width, a, b), B.join(width, b, a))

def half(+xs: List<&2, Nat>, +i: Nat) -> Nat:
  join(8n, W.byte(xs, i), W.byte(xs, Nat.add(i, 1n)))

def word(+xs: List<&2, Nat>, +i: Nat) -> Nat:
  join(16n, half(xs, i), half(xs, Nat.add(i, 2n)))

def assembled(width: Nat, +xs: List<&2, Nat>, +i: Nat) -> Nat:
  match width:
    case 1n:
      W.byte(xs, i)
    case 2n:
      half(xs, i)
    case 4n:
      word(xs, i)
    case 8n:
      join(32n, word(xs, i), word(xs, Nat.add(i, 4n)))
    case _:
      0n

# Keep the original cursor separate from the shrinking input used for
# induction. An out-of-bounds offset must leave even a bad cursor intact.
def paths(+xs: List<&2, Nat>, +i: Nat, m: Nat, +data: List<&2, Nat>, old: Nat, next: Nat) -> S.Value:
  +n = S.count(xs)
  +w = Laws.width()
  bits = assembled(w, xs, i)
  hit : S.Value = S.Good{E.updated(Laws.format(), data, 0n, next, True{}, bits)}
  +miss : S.Value = S.Good{E.updated(Laws.format(), data, old, 0n, False{}, 0n)}
  S.choose(S.bit(Nat.is_le(i, n)),
    S.choose(S.bit(Nat.is_le(w, S.difference(m, n, i))),
      checks(w, i, n, added(Nat.add(i, w), n, hit)), miss), miss)

def decide(+xs: List<&2, Nat>, +i: Nat, m: Nat, data: List<&2, Nat>, old: Nat, next: Nat) ->
  {paths(xs, i, m, data, old, next) ==
    S.Good{E.updated(Laws.format(), data, old, next, Field.fits(xs, i), E.grouped(Field.bytes(xs, i)))} : S.Value}:
  match xs i:
    case Nil{} 1n+n:
      {==}
    case Nil{} 0n:
      {==}
    case a <> Nil{} 0n:
      {==}
    case a <> b <> Nil{} 0n:
      {==}
    case a <> b <> c <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> j <> t 0n:
      {==}
    case h <> t 1n+n:
      decide(t, n, m, data, old, next)

def exact(+xs: List<&2, Nat>, +i: Nat, m: Nat) ->
  {paths(xs, i, m, xs, i, Nat.add(i, Laws.width())) == S.Good{User.expected(xs, i)} : S.Value}:
  %E.regroup(Field.bytes(xs, i)) :
    {paths(xs, i, m, xs, i, Nat.add(i, Laws.width())) ==
      S.Good{E.updated(Laws.format(), xs, i, Nat.add(Laws.width(), i), Field.fits(xs, i), _)} : S.Value}
  %A.swap(i, Laws.width()) :
    {paths(xs, i, m, xs, i, Nat.add(i, Laws.width())) ==
      S.Good{E.updated(Laws.format(), xs, i, _, Field.fits(xs, i), E.grouped(Field.bytes(xs, i)))} : S.Value}
  decide(xs, i, m, xs, i, Nat.add(i, Laws.width()))

def Target.execution(data, pos, ptr, location, modulus):
  +xs = data
  +i = pos
  +m = modulus
  Equal.trans(S.Value, W.run(Target.code(), Target.inputs(xs, i, ptr, location), m),
    S.Good{User.expected(xs, i)}, G.eval(C.tree(), C.inputs(xs, i), S.Modulo{m}),
    exact(xs, i, 64n),
    Equal.sym(S.Value, G.eval(C.tree(), C.inputs(xs, i), S.Modulo{m}), S.Good{User.expected(xs, i)},
      R.returned(C.tree(), C.inputs(xs, i), m, User.expected(xs, i), Laws.read_and_advance(xs, i))))
