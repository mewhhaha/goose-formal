import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Bounds.bend as B
import ./Signed.bend as Z
import ./Refine.bend as R
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.borrow(data, at, size):
  V.read(data, at, size)

def contents(+data: List<&2, Nat>, +at: Nat, +size: Nat, +i: Nat,
             hit: {V.expected(data, at, size) == S.Pair{S.View{at, size, data}, S.Bit{True{}}} : S.Atom}
                  & B.Truth(V.fits(S.count(data), at, size)),
             interior: {Nat.is_lt(i, size) == True{} : Bool} & Z.Below(i, size)) ->
  (&byte:Nat ->
    {S.fetch(data, Nat.add(at, i)) == S.word(byte) : S.Value}
    & {S.apply(~S.index, S.first(Model.run(data, at, size)), S.word(i)) == S.word(byte) : S.Value}):
  (fit, present) = hit
  (within, here) = interior
  %Equal.sym(S.Value, Model.run(data, at, size), S.Good{V.expected(data, at, size)}, Laws.borrow(data, at, size)) :
    (&b:Nat -> {S.fetch(data, Nat.add(at, i)) == S.word(b) : S.Value}
      & {S.apply(~S.index, S.first(_), S.word(i)) == S.word(b) : S.Value})
  %Equal.sym(S.Atom, V.expected(data, at, size), S.Pair{S.View{at, size, data}, S.Bit{True{}}}, fit) :
    (&b:Nat -> {S.fetch(data, Nat.add(at, i)) == S.word(b) : S.Value}
      & {S.apply(~S.index, S.first(S.Good{_}), S.word(i)) == S.word(b) : S.Value})
  %Equal.sym(Bool, Nat.is_lt(i, size), True{}, within) :
    (&b:Nat -> {S.fetch(data, Nat.add(at, i)) == S.word(b) : S.Value}
      & {S.within(_, S.fetch(data, Nat.add(at, i))) == S.word(b) : S.Value})
  R.together(Nat, S.Value, b => S.word(b), S.fetch(data, Nat.add(at, i)), S.fetch(data, Nat.add(at, i)),
    V.locate(data, at, size, i, present, here), b => proof => proof)

def Laws.contents(data, at, size, i, valid, inside):
  contents(data, at, size, i, V.accepted(data, at, size, V.fits(S.count(data), at, size), valid),
    V.in_range(i, size, inside))

def Safety.total(data, at, size):
  (V.expected(data, at, size), Laws.borrow(data, at, size))
