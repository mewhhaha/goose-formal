import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def commit(+fits: Bool, +cell: S.Value) ->
  {S.seq(S.within(fits, cell), S.apply(~S.pair, S.bit(True{}), S.within(fits, cell))) ==
    S.within(fits, S.apply(~S.pair, S.bit(True{}), cell)) : S.Value}:
  match fits cell:
    case True{} S.Good{v}:
      {==}
    case True{} S.Fault{}:
      {==}
    case False{} _:
      {==}

def Laws.move(xs, pos, ok, size):
  match ok:
    case False{}:
      {==}
    case True{}:
      commit(Laws.allowed(xs, pos, True{}, size), S.cursor(xs, Nat.add(size, pos)))

def flag(x: S.Value) -> Bool:
  match x:
    case S.Good{S.Bit{b}}:
      b
    case _:
      False{}

def accept(+fits: Bool, +v: S.Atom, valid: {S.bit(fits) == S.bit(True{}) : S.Value}) ->
  {S.within(fits, S.Good{v}) == S.Good{v} : S.Value}:
  %Equal.sym(S.Value, S.bit(fits), S.bit(True{}), valid) :
    {S.within(flag(_), S.Good{v}) == S.Good{v} : S.Value}
  {==}

def Safety.total(xs, pos, ok, size, valid):
  match ok:
    case False{}:
      (Laws.result(xs, pos, False{}, size), {==})
    case True{}:
      +v = Laws.result(xs, pos, True{}, size)
      +fits = Laws.allowed(xs, pos, True{}, size)
      (v, Equal.trans(S.Value, Model.run(xs, pos, True{}, size), S.within(fits, S.Good{v}),
        S.Good{v}, Laws.move(xs, pos, True{}, size), accept(fits, v, valid)))

def Safety.satisfiable():
  (1n <> Nil{}, (0n, (True{}, (1n, {==}))))

# The Boolean result and the entire cursor are part of the summary.
def Safety.effect(xs, pos, ok, size, valid):
  {==}
