import Base
import ./Semantics.bend as S
import ./Target.bend as Target

def branch(nonzero: Bool, same: Bool, yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(nonzero), S.choose(S.bit(Bool.not(same)), no, yes), no) ==
   S.choose(S.choose(S.bit(nonzero), S.bit(same), S.bit(False{})), yes, no) : S.Value}:
  match nonzero same:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def Target.execution(dest,reached,place,record,m):
  +place = place
  branch(Nat.is_ne(place,0n), Nat.is_eq(place,dest), S.word(reached), S.boundary(True{},0n))
