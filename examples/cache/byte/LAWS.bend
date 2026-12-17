import Base
import ./CacheRound.bend as C
import ./Model.bend as Model
import ./Semantics.bend as S

# A byte atom enters the word stream above the byte alphabet.
law marker:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  for +count: Nat
  for +v: Nat
  for ok: {S.bit(Nat.is_lt(v,256n)) == S.bit(True{}) : S.Value}
  {Model.run(a,b,c,d,count,v) == S.Good{C.absorb(a,b,c,d,count,Nat.add(v,256n))} : S.Value}
