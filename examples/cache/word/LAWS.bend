import Base
import ./CacheRound.bend as C
import ./Model.bend as Model
import ./Semantics.bend as S

law absorb:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +count: Nat
  for +v: Nat
  {Model.run(a,b,c,d,count,v) == S.Good{C.absorb(a,b,c,d,count,v)} : S.Value}
