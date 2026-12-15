import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./PROOF.bend as User
import ./Field.bend as Field
import ./Model.bend as Model
import ./Semantics.bend as S

# Compare the checked call with the original call after the arguments
# have been evaluated. The offset read is the only source of the flag.
def advance(+cell: S.Value, +next: S.Value, +ok: S.Value, fits: Bool) -> S.Value:
  allowed = S.binary(S.Or{}, S.Exact{}, S.invert(ok), S.bit(fits))
  +updated = S.choose(ok, next, cell)
  S.seq(ok, S.choose(allowed, S.seq(updated, S.apply(~S.pair, ok, updated)), S.Fault{}))

def guarded(+xs: List<&2, Nat>, +pos: Nat, +out: S.Value) -> S.Value:
  +fits = Field.fits(xs, pos)
  next = S.within(fits, S.cursor(xs, Nat.add(Laws.width(), pos)))
  call = advance(S.cursor(xs, pos), next, S.second(out), fits)
  S.seq(out, S.seq(S.first(out), S.seq(S.second(out), S.finish(S.first(out), call))))

def same(+xs: List<&2, Nat>, +pos: Nat, +v: S.Atom, +ok: Bool,
         valid: {ok == Field.fits(xs, pos) : Bool}) ->
  {guarded(xs, pos, S.Good{S.Pair{v, S.Bit{ok}}}) ==
    User.consume(S.cursor(xs, pos), S.Good{S.Pair{v, S.Bit{ok}}}) : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %valid :
        {S.finish(S.Good{v}, S.choose(S.bit(_),
          S.seq(S.within(_, S.cursor(xs, Nat.add(Laws.width(), pos))),
            S.apply(~S.pair, S.bit(True{}), S.within(_, S.cursor(xs, Nat.add(Laws.width(), pos))))), S.Fault{})) ==
         User.commit(v, S.within(_, S.cursor(xs, Nat.add(Laws.width(), pos)))) : S.Value}
      {==}

def Safety.calls(xs, pos):
  %Equal.sym(S.Value, Model.callee0(S.view(xs), S.word(pos)),
    S.Good{S.Pair{Field.payload(xs, pos), S.Bit{Field.fits(xs, pos)}}}, Field.read(xs, pos)) :
    {guarded(xs, pos, _) == User.consume(S.cursor(xs, pos), _) : S.Value}
  same(xs, pos, Field.payload(xs, pos), Field.fits(xs, pos), {==})

# Substitution leaves the returned flag and final cursor unchanged.
def Safety.summaries(xs, pos):
  Safety.calls(xs, pos)
