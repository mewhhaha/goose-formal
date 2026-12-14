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

def hit(data: List<&2, Nat>, at: Nat, n: Nat) -> S.Value:
  S.Good{S.Pair{S.View{at, n, data}, S.Bit{True{}}}}

def miss(data: List<&2, Nat>) -> S.Value:
  S.Good{S.Pair{S.View{0n, 0n, data}, S.Bit{False{}}}}

def merge(data: List<&2, Nat>, at: Nat, size: Nat, ok: Bool) ->
  {S.choose(S.bit(ok), hit(data, at, size), miss(data)) == S.Good{V.answer(data, at, size, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(data, at, size, ptr, modulus):
  +data = data
  +at = at
  +size = size
  +m = modulus
  +run = W.run(Target.code(), Target.inputs(data, at, size, ptr), m)
  +out = V.expected(data, at, size)
  +source = G.eval(C.tree(), C.inputs(data, at, size), S.Modulo{m})
  +ok = V.fits(S.count(data), at, size)
  Equal.trans(S.Value, run, S.Good{out}, source,
    Equal.trans(S.Value, run, S.choose(S.bit(ok), hit(data, at, size), miss(data)), S.Good{out},
      P.packed(S.count(data), at, size, 64n, n => hit(data, at, n), miss(data)),
      merge(data, at, size, ok)),
    Equal.sym(S.Value, source, S.Good{out},
      R.returned(C.tree(), C.inputs(data, at, size), m, out, Laws.borrow(data, at, size))))
