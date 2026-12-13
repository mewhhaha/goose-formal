import Base
import ./Semantics.bend as S
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def select(nonzero: Bool, same: Bool, reached: Nat) ->
  {S.choose(S.choose(S.bit(nonzero), S.bit(same), S.bit(False{})),
    S.word(reached), S.boundary(True{},0n)) ==
   S.Good{Bool.pick(S.Atom, Bool.and(nonzero,same), S.Word{reached}, S.Limit{True{},0n})} : S.Value}:
  match nonzero same:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def Laws.destination(dest, reached, place):
  +place = place
  select(Nat.is_ne(place,0n), Nat.is_eq(place,dest), reached)

def Safety.total(dest, reached, place):
  (Laws.expected(dest,reached,place), Laws.destination(dest,reached,place))
