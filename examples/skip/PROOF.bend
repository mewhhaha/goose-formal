import Base
import ./Semantics.bend as S
import ./Bounds.bend as B
import ./Slices.bend as V
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def paths(+data: List<&2, Nat>, pos: Nat, +end: Nat, guard: S.Value) -> S.Value:
  S.choose(S.invert(guard), S.apply(~S.pair, S.bit(False{}), S.cursor(data, pos)),
    S.bind(S.within(Nat.is_le(end, S.count(data)), S.cursor(data, end)),
      +next => S.apply(~S.pair, S.bit(True{}), next)))

def move(+data: List<&2, Nat>, +pos: Nat, size: Nat, +ok: Bool) ->
  {S.choose(S.invert(S.bit(ok)), S.apply(~S.pair, S.bit(False{}), S.cursor(data, pos)),
    S.bind(S.within(ok, S.cursor(data, Nat.add(pos, size))),
      +next => S.apply(~S.pair, S.bit(True{}), next))) == S.Good{Laws.result(data, pos, size, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.skip_if_available(data, pos, size):
  +len = S.count(data)
  +out : S.Value = S.Good{Laws.expected(data, pos, size)}
  %B.swap(pos, size) : {paths(data, pos, _, V.guard(len, pos, size)) == out : S.Value}
  %Equal.sym(S.Value, V.guard(len, pos, size), S.bit(V.fits(len, pos, size)), V.range(len, pos, size)) :
    {paths(data, pos, Nat.add(pos, size), _) == out : S.Value}
  move(data, pos, size, V.fits(len, pos, size))

def Safety.total(data, pos, size):
  (Laws.expected(data, pos, size), Laws.skip_if_available(data, pos, size))
