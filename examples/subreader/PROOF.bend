import Base
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def consume(+data: List<&2, Nat>, +at: Nat, +size: Nat) ->
  {Model.callee0(S.cursor(data, at), S.word(size)) ==
    S.Good{V.consumed(data, at, size, size, V.fits(S.count(data), at, size))} : S.Value}:
  +ok = V.fits(S.count(data), at, size)
  %Equal.sym(S.Value, V.paths(data, at, size), S.Good{V.expected(data, at, size)}, V.read(data, at, size)) :
    {V.consume(S.cursor(data, at), S.word(size), _) == S.Good{V.consumed(data, at, size, size, ok)} : S.Value}
  V.finish(data, at, size, size, ok, {==})

def child(+out: S.Value) -> S.Value:
  +parent = S.second(out)
  +pair = S.first(out)
  +data = S.first(pair)
  +ok = S.second(pair)
  S.seq(out, S.seq(parent, S.seq(pair, S.seq(data, S.seq(ok,
    S.apply(~S.pair, S.apply(~S.pair, Model.callee1(data), ok), parent))))))

def Laws.partition(data, at, size):
  %Equal.sym(S.Value, Model.callee0(S.cursor(data, at), S.word(size)),
    S.Good{V.consumed(data, at, size, size, V.fits(S.count(data), at, size))}, consume(data, at, size)) :
    {child(_) == S.Good{Laws.expected(data, at, size)} : S.Value}
  {==}

def Safety.total(data, at, size):
  (Laws.expected(data, at, size), Laws.partition(data, at, size))
