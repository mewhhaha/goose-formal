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

# The count determines only the packed length. The position update
# independently adds the original width to the old position.
def hit(+data: List<&2, Nat>, +at: Nat, width: Nat, n: Nat, ok: Bool) -> S.Value:
  S.choose(S.bit(ok),
    S.Good{S.Pair{S.Pair{S.View{at, n, data}, S.Bit{True{}}},
      S.Pair{S.View{0n, S.count(data), data}, S.Word{Nat.add(at, width)}}}}, S.Fault{})

def miss(data: List<&2, Nat>, at: Nat) -> S.Value:
  S.Good{V.consumed(data, at, 0n, 0n, False{})}

def field(layout: L.Layout, base: Nat, +data: List<&2, Nat>, +at: Nat, width: Nat, +w: Nat, ok: Bool) -> S.Value:
  L.wrap(S.count(data), at, w, L.count(layout, base, data, at, w), n => hit(data, at, width, n, ok))

def merge(data: List<&2, Nat>, at: Nat, width: Nat, n: Nat, ok: Bool) ->
  {S.choose(S.bit(ok), hit(data, at, width, n, ok), miss(data, at)) ==
    S.Good{V.consumed(data, at, width, n, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(data, at, width, ptr, location, modulus):
  +data = data
  +at = at
  +width = width
  +ptr = ptr
  +m = modulus
  +layout = L.layout(Target.code())
  +run = W.run(Target.code(), Target.inputs(data, at, width, ptr, location), m)
  +out = Laws.expected(data, at, width)
  +source = G.eval(C.tree(), C.inputs(data, at, width), S.Modulo{m})
  +ok = V.fits(S.count(data), at, width)
  +n = N.length(data, at, width)
  +entry = S.choose(S.bit(ok), field(layout, ptr, data, at, width, width, ok), miss(data, at))
  Equal.trans(S.Value, run, S.Good{out}, source,
    Equal.trans(S.Value, run, entry, S.Good{out},
      P.packed(S.count(data), at, width, 64n,
        w => field(layout, ptr, data, at, width, w, ok), miss(data, at)),
      Equal.trans(S.Value, entry, S.choose(S.bit(ok), hit(data, at, width, n, ok), miss(data, at)), S.Good{out},
        L.selected(layout, ptr, data, at, width, x => hit(data, at, width, x, ok), miss(data, at), ok, {==}, {==}),
        merge(data, at, width, n, ok))),
    Equal.sym(S.Value, source, S.Good{out},
      R.returned(C.tree(), C.inputs(data, at, width), m, out, Laws.consume(data, at, width))))
