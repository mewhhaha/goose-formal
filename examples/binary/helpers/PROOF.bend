import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Semantics.bend as S
import ./Endian.bend as E

def fits(xs: List<&2, Nat>, i: Nat) -> Bool:
  E.fits(Laws.width(), xs, i)

def bytes(xs: List<&2, Nat>, i: Nat) -> List<&2, Nat>:
  E.digits(Laws.little(), Laws.width(), xs, i)

# Cover arbitrary offsets by induction. At offset zero, expose enough of
# the list to reduce the longest supported read and the end-of-input test.
def grouped(+xs: List<&2, Nat>, +i: Nat) ->
  {Model.run(xs, i) ==
    S.within(fits(xs, i), S.word(E.grouped(bytes(xs, i)))) : S.Value}:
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

def Laws.decode_field(xs, pos):
  %E.regroup(bytes(xs, pos)) : {Model.run(xs, pos) == S.within(fits(xs, pos), S.word(_)) : S.Value}
  grouped(xs, pos)

def flag(value: S.Value) -> Bool:
  match value:
    case S.Good{S.Bit{b}}:
      b
    case _:
      False{}

def accept(+fits: Bool, +v: S.Atom, valid: {S.bit(fits) == S.bit(True{}) : S.Value}) ->
  {S.within(fits, S.Good{v}) == S.Good{v} : S.Value}:
  %Equal.sym(S.Value, S.bit(fits), S.bit(True{}), valid) :
    {S.within(flag(_), S.Good{v}) == S.Good{v} : S.Value}
  {==}

def Safety.total(xs, pos, valid):
  +v : S.Atom = S.Word{E.decode(bytes(xs, pos))}
  +ok = fits(xs, pos)
  (v, Equal.trans(S.Value, Model.run(xs, pos), S.within(ok, S.Good{v}), S.Good{v},
    Laws.decode_field(xs, pos), accept(ok, v, valid)))

def Safety.satisfiable():
  ([1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n], (0n, {==}))
