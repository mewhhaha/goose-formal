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

def hit(+data: List<&2, Nat>, +at: Nat, size: Nat, n: Nat, ok: Bool) -> S.Value:
  S.choose(S.bit(ok),
    S.Good{S.Pair{S.Pair{S.Pair{S.View{at, n, data}, S.Word{0n}}, S.Bit{True{}}},
      S.Pair{S.View{0n, S.count(data), data}, S.Word{Nat.add(at, size)}}}}, S.Fault{})

def miss(data: List<&2, Nat>, at: Nat) -> S.Value:
  S.Good{Laws.result(data, at, 0n, False{})}

# The packed length is obtained by subtraction, whereas the new cursor
# is computed by an independent addition of the original request size.
def merge(data: List<&2, Nat>, at: Nat, size: Nat, ok: Bool) ->
  {S.choose(S.bit(ok), hit(data, at, size, size, ok), miss(data, at)) ==
   S.Good{Laws.result(data, at, size, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(data, at, size, ptr, location, dest, modulus):
  +data = data
  +at = at
  +size = size
  +m = modulus
  +run = W.run(Target.code(), Target.inputs(data, at, size, ptr, location, dest), m)
  +out = Laws.expected(data, at, size)
  +source = G.eval(C.tree(), C.inputs(data, at, size), S.Modulo{m})
  +ok = V.fits(S.count(data), at, size)
  Equal.trans(S.Value, run, S.Good{out}, source,
    Equal.trans(S.Value, run, S.choose(S.bit(ok), hit(data, at, size, size, ok), miss(data, at)), S.Good{out},
      P.packed(S.count(data), at, size, 64n, n => hit(data, at, size, n, ok), miss(data, at)),
      merge(data, at, size, ok)),
    Equal.sym(S.Value, source, S.Good{out},
      R.returned(C.tree(), C.inputs(data, at, size), m, out, Laws.partition(data, at, size))))
