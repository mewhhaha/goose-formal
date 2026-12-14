import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Bounds.bend as B
import ./Target.bend as Target
import ./LAWS.bend as Laws
import ./PROOF.bend as User

# The compiled control flow checks the range, rejects a failed index
# check, loads one byte, and only then commits the updated position.
# Leave the two final states abstract while inducting on the offset.
def paths(+xs: List<&2, Nat>, +i: Nat, m: Nat, hit: S.Value, +miss: S.Value) -> S.Value:
  +n = S.count(xs)
  S.choose(S.bit(Nat.is_le(i, n)),
    S.choose(S.bit(Nat.is_le(1n, S.difference(m, n, i))),
      S.choose(S.bit(Nat.is_ge(i, n)), S.Fault{},
        S.choose(S.bit(Nat.is_lt(i, n)),
          S.choose(S.bit(Nat.is_le(Nat.add(i, 1n), n)), hit, S.Fault{}), S.Fault{})), miss), miss)

def decide(xs: List<&2, Nat>, i: Nat, m: Nat, hit: S.Value, miss: S.Value) ->
  {paths(xs, i, m, hit, miss) == S.choose(S.bit(Laws.fits(xs, i)), hit, miss) : S.Value}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+n:
      {==}
    case h <> Nil{} 0n:
      {==}
    case h <> v <> t 0n:
      {==}
    case h <> t 1n+n:
      decide(t, n, m, hit, miss)

def selected(xs: List<&2, Nat>, i: Nat) ->
  {Bool.pick(Nat, Laws.fits(xs, i), W.byte(xs, i), 0n) == Laws.byte(xs, i) : Nat}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+n:
      {==}
    case h <> Nil{} 0n:
      {==}
    case h <> v <> t 0n:
      {==}
    case h <> t 1n+n:
      selected(t, n)

def hit(xs: List<&2, Nat>, i: Nat, v: Nat) -> S.Value:
  S.apply(~S.pair, S.Good{S.Pair{S.Word{v}, S.Bit{True{}}}}, S.cursor(xs, Nat.add(i, 1n)))

def miss(xs: List<&2, Nat>, i: Nat) -> S.Value:
  S.Good{Laws.result(xs, i, 0n, False{})}

def merge(xs: List<&2, Nat>, i: Nat, v: Nat, ok: Bool) ->
  {S.choose(S.bit(ok), hit(xs, i, v), miss(xs, i)) ==
   S.Good{Laws.result(xs, i, Bool.pick(Nat, ok, v, 0n), ok)} : S.Value}:
  match ok:
    case True{}:
      %B.swap(1n, i) :
        {S.apply(~S.pair, S.Good{S.Pair{S.Word{v}, S.Bit{True{}}}}, S.cursor(xs, _)) ==
          S.Good{Laws.result(xs, i, v, True{})} : S.Value}
      {==}
    case False{}:
      {==}

def exact(+xs: List<&2, Nat>, +i: Nat, m: Nat) ->
  {paths(xs, i, m, hit(xs, i, W.byte(xs, i)), miss(xs, i)) == S.Good{Laws.expected(xs, i)} : S.Value}:
  +on_hit = hit(xs, i, W.byte(xs, i))
  +on_miss = miss(xs, i)
  %selected(xs, i) : {paths(xs, i, m, on_hit, on_miss) == S.Good{Laws.result(xs, i, _, Laws.fits(xs, i))} : S.Value}
  Equal.trans(S.Value, paths(xs, i, m, on_hit, on_miss),
    S.choose(S.bit(Laws.fits(xs, i)), on_hit, on_miss),
    S.Good{Laws.result(xs, i, Bool.pick(Nat, Laws.fits(xs, i), W.byte(xs, i), 0n), Laws.fits(xs, i))},
    decide(xs, i, m, on_hit, on_miss), merge(xs, i, W.byte(xs, i), Laws.fits(xs, i)))

# Conversion checks that the actual instruction stream reduces to paths.
# Use the source contract for the other half of the equality.
def Target.execution(data, pos, ptr, location, modulus):
  +xs = data
  +i = pos
  +m = modulus
  Equal.trans(S.Value, W.run(Target.code(), Target.inputs(xs, i, ptr, location), m),
    S.Good{Laws.expected(xs, i)}, G.eval(C.tree(), C.inputs(xs, i), S.Modulo{m}),
    exact(xs, i, 64n),
    Equal.sym(S.Value, G.eval(C.tree(), C.inputs(xs, i), S.Modulo{m}), S.Good{Laws.expected(xs, i)},
      R.returned(C.tree(), C.inputs(xs, i), m, Laws.expected(xs, i), Laws.read_and_advance(xs, i))))
