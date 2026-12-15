import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Requires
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

# The first call binds the underlying byte view and position. Its
# transitive helper calls have their own range checks, including the
# second half of a split word. Eight bytes cover the widest offset read.
def checked(+xs: List<&2,Nat>, pos: Nat) -> S.Value:
  G.eval(K.enforce(C.body1(),Requires.rules()),G.Bind{2n,S.word(pos),
    G.Bind{1n,S.view(xs),G.EmptyEnv{}}},S.Exact{})

def bounds(+xs: List<&2,Nat>, +pos: Nat) ->
  {checked(xs,pos) == Model.callee0(S.view(xs),S.word(pos)) : S.Value}:
  match xs pos:
    case Nil{} 1n+i:
      {==}
    case Nil{} 0n:
      {==}
    case a <> Nil{} 0n:
      {==}
    case a <> b <> Nil{} 0n:
      {==}
    case a <> b <> c <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> i <> t 0n:
      {==}
    case h <> t 1n+i:
      bounds(t,i)

def Safety.calls(xs, pos):
  +xs = xs
  +pos = pos
  %Equal.sym(S.Value,checked(xs,pos),Model.callee0(S.view(xs),S.word(pos)),bounds(xs,pos)) :
    {guarded(xs,pos,_) == User.consume(S.cursor(xs,pos),Model.callee0(S.view(xs),S.word(pos))) : S.Value}
  %Equal.sym(S.Value, Model.callee0(S.view(xs), S.word(pos)),
    S.Good{S.Pair{Field.payload(xs, pos), S.Bit{Field.fits(xs, pos)}}}, Field.read(xs, pos)) :
    {guarded(xs, pos, _) == User.consume(S.cursor(xs, pos), _) : S.Value}
  same(xs, pos, Field.payload(xs, pos), Field.fits(xs, pos), {==})

# Substitution leaves the returned flag and final cursor unchanged.
def Safety.summaries(xs, pos):
  Safety.calls(xs, pos)
