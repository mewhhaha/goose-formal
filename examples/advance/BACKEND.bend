import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Bounds.bend as B
import ./Target.bend as Target

def source(+cell: S.Value) -> S.Value:
  S.seq(cell, S.apply(~S.pair, S.bit(True{}), cell))

def written(+fits: Bool, +cell: S.Value) ->
  {S.choose(S.bit(fits), S.apply(~S.pair, S.bit(True{}), cell), S.Fault{}) ==
    source(S.within(fits, cell)) : S.Value}:
  match fits cell:
    case True{} S.Good{v}:
      {==}
    case True{} S.Fault{}:
      {==}
    case False{} _:
      {==}

def Target.execution(xs, pos, ok, size, ptr, location, m):
  match ok:
    case False{}:
      {==}
    case True{}:
      +xs = xs
      +pos = pos
      +size = size
      %B.swap(pos, size) :
        {W.run(Target.code(), Target.inputs(xs, pos, True{}, size, ptr, location), m) ==
         source(S.within(Nat.is_le(_, S.count(xs)), S.cursor(xs, _))) : S.Value}
      written(Nat.is_le(Nat.add(pos, size), S.count(xs)), S.cursor(xs, Nat.add(pos, size)))
