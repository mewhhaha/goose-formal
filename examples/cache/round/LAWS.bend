import Base
import ./CacheRound.bend as C
import ./Model.bend as Model
import ./Semantics.bend as S

law lanes:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  {Model.run(a,b,c,d) == S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})} : S.Value}
