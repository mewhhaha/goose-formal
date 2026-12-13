import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Bounds.bend as B
import ./Slices.bend as V
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def consume(+cell: S.Value, size: S.Value, +out: S.Value) -> S.Value:
  +ok = S.second(out)
  +next = S.choose(ok, S.apply(~S.advance, cell, size), cell)
  S.seq(out, S.seq(S.first(out), S.seq(ok, S.seq(next,
    S.apply(~S.pair, S.apply(~S.pair, S.first(out), ok), next)))))

def commit(data: List<&2, Nat>, pos: Nat, size: Nat, +next: S.Value) -> S.Value:
  S.seq(next, S.apply(~S.pair, S.Good{V.answer(data, pos, size, True{})}, next))

def finish(+data: List<&2, Nat>, +pos: Nat, +size: Nat, ok: Bool,
           valid: {ok == V.fits(S.count(data), pos, size) : Bool}) ->
  {consume(S.cursor(data, pos), S.word(size), S.Good{V.answer(data, pos, size, ok)}) ==
    S.Good{Laws.result(data, pos, size, ok)} : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +goal : S.Value = S.Good{Laws.result(data, pos, size, True{})}
      %B.swap(pos, size) :
        {commit(data, pos, size, S.within(Nat.is_le(_, S.count(data)), S.cursor(data, _))) == goal : S.Value}
      %valid :
        {commit(data, pos, size, S.within(_, S.cursor(data, Nat.add(pos, size)))) == goal : S.Value}
      {==}

def Laws.consume(data, pos, size):
  %Equal.sym(S.Value, Model.callee0(S.view(data), S.word(pos), S.word(size)),
    S.Good{V.expected(data, pos, size)}, V.read(data, pos, size)) :
    {consume(S.cursor(data, pos), S.word(size), _) == S.Good{Laws.expected(data, pos, size)} : S.Value}
  finish(data, pos, size, V.fits(S.count(data), pos, size), {==})

def Safety.total(data, pos, size):
  (Laws.expected(data, pos, size), Laws.consume(data, pos, size))
