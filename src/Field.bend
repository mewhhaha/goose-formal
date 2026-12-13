import Base
import ./LAWS.bend as Laws
import ./Semantics.bend as S
import ./Endian.bend as E

def fits(xs: List<&2, Nat>, i: Nat) -> Bool:
  E.fits(Laws.width(), xs, i)

def bytes(xs: List<&2, Nat>, i: Nat) -> List<&2, Nat>:
  E.digits(Laws.little(), Laws.width(), xs, i)

def payload(+xs: List<&2, Nat>, +i: Nat) -> S.Atom:
  E.typed(Laws.format(), Bool.pick(Nat, fits(xs, i), E.decode(bytes(xs, i)), 0n))

# Cover arbitrary offsets by induction. At offset zero, expose enough of
# the list to reduce the longest supported read and the end-of-input test.
def grouped(+xs: List<&2, Nat>, +i: Nat) ->
  {Laws.offset(xs, i) ==
    S.Good{E.selected(Laws.format(), fits(xs, i), E.grouped(bytes(xs, i)))} : S.Value}:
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
  {Laws.offset(xs, i) ==
    S.Good{S.Pair{payload(xs, i), S.Bit{fits(xs, i)}}} : S.Value}:
  %E.regroup(bytes(xs, i)) :
    {Laws.offset(xs, i) == S.Good{E.selected(Laws.format(), fits(xs, i), _)} : S.Value}
  grouped(xs, i)
