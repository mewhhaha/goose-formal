import Base
import ./Model.bend as Model
import ./Semantics.bend as S

# Only a nonzero place matching the destination gets its reachability
# identifier. For every other input the function returns -1.
def expected(dest: Nat, reached: Nat, +place: Nat) -> S.Atom:
  Bool.pick(S.Atom, Bool.and(Nat.is_ne(place,0n), Nat.is_eq(place,dest)),
    S.Word{reached}, S.Limit{True{},0n})

law destination:
  for dest: Nat
  for reached: Nat
  for place: Nat
  {Model.run(dest, reached, place) == S.Good{expected(dest,reached,place)} : S.Value}
