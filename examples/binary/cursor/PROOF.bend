import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Endian.bend as E
import ./Field.bend as Field

def expected(xs: List<&2, Nat>, i: Nat) -> S.Atom:
  E.cursor(Laws.little(), Laws.width(), Laws.format(), xs, i)

def consume(cell: S.Value, +out: S.Value) -> S.Value:
  S.seq(out, S.seq(S.first(out), S.seq(S.second(out),
    S.finish(S.first(out), Model.callee1(cell, S.second(out), S.word(Laws.width()))))))

def commit(v: S.Atom, +next: S.Value) -> S.Value:
  S.finish(S.Good{v}, S.seq(next, S.apply(~S.pair, S.bit(True{}), next)))

def result(xs: List<&2, Nat>, +pos: Nat, v: S.Atom, +ok: Bool) -> S.Atom:
  after = Bool.pick(Nat, ok, Nat.add(Laws.width(), pos), pos)
  S.Pair{S.Pair{v, S.Bit{ok}}, E.position(xs, after)}

# The flag returned by the offset overload is exactly the condition
# needed for the callee to change the cursor without overflow.
def advance(xs: List<&2, Nat>, i: Nat, v: S.Atom, ok: Bool,
            valid: {ok == Field.fits(xs, i) : Bool}) ->
  {consume(S.cursor(xs, i), S.Good{S.Pair{v, S.Bit{ok}}}) ==
    S.Good{result(xs, i, v, ok)} : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %valid : {commit(v, S.within(_, S.cursor(xs, Nat.add(Laws.width(), i)))) ==
        S.Good{result(xs, i, v, True{})} : S.Value}
      {==}

def Laws.read_and_advance(xs, i):
  +xs = xs
  +i = i
  %Equal.sym(S.Value, Model.callee0(S.view(xs), S.word(i)),
    S.Good{S.Pair{Field.payload(xs, i), S.Bit{Field.fits(xs, i)}}}, Field.read(xs, i)) :
    {consume(S.cursor(xs, i), _) == S.Good{expected(xs, i)} : S.Value}
  advance(xs, i, Field.payload(xs, i), Field.fits(xs, i), {==})

def Safety.total(xs, i):
  (expected(xs, i), Laws.read_and_advance(xs, i))
