import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Slices.bend as V
import ./Packing.bend as P
import ./Scan.bend as N
import ./Loop.bend as L
import ./Target.bend as Target
import ./LAWS.bend as Laws
import ./PROOF.bend as User

def hit(data: List<&2, Nat>, at: Nat, n: Nat) -> S.Value:
  S.Good{S.Pair{S.View{at, n, data}, S.Bit{True{}}}}

def miss(data: List<&2, Nat>) -> S.Value:
  S.Good{S.Pair{S.View{0n, 0n, data}, S.Bit{False{}}}}

def field(layout: L.Layout, base: Nat, +data: List<&2, Nat>, +at: Nat, +width: Nat) -> S.Value:
  L.wrap(S.count(data), at, width, L.count(layout, base, data, at, width), n => hit(data, at, n))

def merge(data: List<&2, Nat>, at: Nat, n: Nat, ok: Bool) ->
  {S.choose(S.bit(ok), hit(data, at, n), miss(data)) == S.Good{V.answer(data, at, n, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# The packed field supplies the loop inputs only on its successful path.
def Target.execution(data, at, width, ptr, modulus):
  +data = data
  +at = at
  +width = width
  +ptr = ptr
  +m = modulus
  +layout = L.layout(Target.code())
  +run = W.run(Target.code(), Target.inputs(data, at, width, ptr), m)
  +out = N.expected(data, at, width)
  +source = G.eval(C.tree(), C.inputs(data, at, width), S.Modulo{m})
  +ok = V.fits(S.count(data), at, width)
  +n = N.length(data, at, width)
  +entry = S.choose(S.bit(ok), field(layout, ptr, data, at, width), miss(data))
  Equal.trans(S.Value, run, S.Good{out}, source,
    Equal.trans(S.Value, run, entry, S.Good{out},
      P.packed(S.count(data), at, width, 64n, w => field(layout, ptr, data, at, w), miss(data)),
      Equal.trans(S.Value, entry, S.choose(S.bit(ok), hit(data, at, n), miss(data)), S.Good{out},
        L.selected(layout, ptr, data, at, width, x => hit(data, at, x), miss(data), ok, {==}, {==}),
        merge(data, at, n, ok))),
    Equal.sym(S.Value, source, S.Good{out},
      R.returned(C.tree(), C.inputs(data, at, width), m, out, Laws.name(data, at, width))))
