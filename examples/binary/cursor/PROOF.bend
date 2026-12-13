import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Endian.bend as E

def fits(xs: List<&2, Nat>, i: Nat) -> Bool:
  E.fits(Laws.width(), xs, i)

def bytes(xs: List<&2, Nat>, i: Nat) -> List<&2, Nat>:
  E.digits(Laws.little(), Laws.width(), xs, i)

def payload(+xs: List<&2, Nat>, +i: Nat) -> S.Atom:
  E.typed(Laws.extend(), Bool.pick(Nat, fits(xs, i), E.decode(bytes(xs, i)), 0n))

def expected(xs: List<&2, Nat>, i: Nat) -> S.Atom:
  E.cursor(Laws.little(), Laws.width(), Laws.extend(), xs, i)

# Cover arbitrary offsets by induction. At offset zero, expose enough of
# the list to reduce the longest supported read and the end-of-input test.
def grouped(+xs: List<&2, Nat>, +i: Nat) ->
  {Model.callee0(S.view(xs), S.word(i)) ==
    S.Good{E.selected(Laws.extend(), fits(xs, i), E.grouped(bytes(xs, i)))} : S.Value}:
  match xs i:
    case Nil{} 1n+n:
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
    case a <> b <> c <> d <> e <> f <> g <> h <> j <> t 0n:
      {==}
    case h <> t 1n+n:
      grouped(t, n)

def read(+xs: List<&2, Nat>, +i: Nat) ->
  {Model.callee0(S.view(xs), S.word(i)) ==
    S.Good{S.Pair{payload(xs, i), S.Bit{fits(xs, i)}}} : S.Value}:
  %E.regroup(bytes(xs, i)) :
    {Model.callee0(S.view(xs), S.word(i)) == S.Good{E.selected(Laws.extend(), fits(xs, i), _)} : S.Value}
  grouped(xs, i)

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
            valid: {ok == fits(xs, i) : Bool}) ->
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
    S.Good{S.Pair{payload(xs, i), S.Bit{fits(xs, i)}}}, read(xs, i)) :
    {consume(S.cursor(xs, i), _) == S.Good{expected(xs, i)} : S.Value}
  advance(xs, i, payload(xs, i), fits(xs, i), {==})

def Safety.total(xs, i):
  (expected(xs, i), Laws.read_and_advance(xs, i))
