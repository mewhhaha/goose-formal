import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def state(a: Nat,b: Nat) -> S.Atom:
  S.Field{0n,S.Word{a},S.Field{2n,S.Word{b},S.EmptyRecord{}}}

def result(+xs: List<&2,List<&2,Nat>>,a: Nat,+b: Nat,+i: Nat,skip: Bool) -> S.Value:
  S.choose(S.bit(skip), S.Good{state(b,a)},
    S.within(Nat.is_lt(i,S.rows(xs)),S.Good{state(S.cell(S.row_at(xs,i),0n),b)}))

law remember:
  for +xs: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for +i: Nat
  for +skip: Bool
  {Model.run(xs,a,b,i,skip) == result(xs,a,b,i,skip) : S.Value}
