import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Semantics.bend as S

# The first call is the offset overload. The second is the helper
# that conditionally advances the reference.
def read(xs: List<&2, Nat>, i: Nat) ->
  {Model.callee0(S.view(xs), S.word(i)) ==
    S.Good{S.Pair{S.Word{Laws.byte(xs, i)}, S.Bit{Laws.fits(xs, i)}}} : S.Value}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+n:
      {==}
    case h <> Nil{} 0n:
      {==}
    case h <> v <> t 0n:
      {==}
    case h <> t 1n+n:
      read(t, n)

def consume(cell: S.Value, +out: S.Value) -> S.Value:
  S.seq(out, S.seq(S.first(out), S.seq(S.second(out),
    S.finish(S.first(out), Model.callee1(cell, S.second(out), S.word(1n))))))

def commit(v: Nat, +next: S.Value) -> S.Value:
  S.finish(S.word(v), S.seq(next, S.apply(~S.pair, S.bit(True{}), next)))

# The successful offset check justifies the increment. On failure the
# old record passes through unchanged, including an out-of-range position.
def advance(xs: List<&2, Nat>, i: Nat, v: Nat, ok: Bool,
            valid: {ok == Laws.fits(xs, i) : Bool}) ->
  {consume(S.cursor(xs, i), S.Good{S.Pair{S.Word{v}, S.Bit{ok}}}) ==
    S.Good{Laws.result(xs, i, v, ok)} : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %valid : {commit(v, S.within(_, S.cursor(xs, 1n+i))) ==
        S.Good{Laws.result(xs, i, v, True{})} : S.Value}
      {==}

def Laws.read_and_advance(xs, i):
  %Equal.sym(S.Value, Model.callee0(S.view(xs), S.word(i)),
    S.Good{S.Pair{S.Word{Laws.byte(xs, i)}, S.Bit{Laws.fits(xs, i)}}}, read(xs, i)) :
    {consume(S.cursor(xs, i), _) == S.Good{Laws.expected(xs, i)} : S.Value}
  advance(xs, i, Laws.byte(xs, i), Laws.fits(xs, i), {==})

def Safety.total(xs, i):
  (Laws.expected(xs, i), Laws.read_and_advance(xs, i))
