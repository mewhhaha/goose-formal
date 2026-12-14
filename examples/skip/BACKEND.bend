import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Slices.bend as V
import ./Packing.bend as P
import ./Target.bend as Target
import ./LAWS.bend as Laws
import ./PROOF.bend as User

def hit(data: List<&2, Nat>, pos: Nat, size: Nat, ok: Bool) -> S.Value:
  S.choose(S.bit(ok), S.Good{Laws.result(data, pos, size, True{})}, S.Fault{})

def decide(data: List<&2, Nat>, pos: Nat, size: Nat, ok: Bool) ->
  {S.choose(S.bit(ok), hit(data, pos, size, ok), S.Good{Laws.result(data, pos, size, False{})}) ==
    S.Good{Laws.result(data, pos, size, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(xs, at, requested, ptr, location, modulus):
  +data = xs
  +pos = at
  +size = requested
  +m = modulus
  +run = W.run(Target.code(), Target.inputs(data, pos, size, ptr, location), m)
  +out = Laws.expected(data, pos, size)
  +source = G.eval(C.tree(), C.inputs(data, pos, size), S.Modulo{m})
  +ok = V.fits(S.count(data), pos, size)
  +yes = hit(data, pos, size, ok)
  +no : S.Value = S.Good{Laws.result(data, pos, size, False{})}
  Equal.trans(S.Value, run, S.Good{out}, source,
    Equal.trans(S.Value, run, S.choose(S.bit(ok), yes, no), S.Good{out},
      P.guard(S.count(data), pos, size, 64n, yes, no), decide(data, pos, size, ok)),
    Equal.sym(S.Value, source, S.Good{out},
      R.returned(C.tree(), C.inputs(data, pos, size), m, out, Laws.skip_if_available(data, pos, size))))
