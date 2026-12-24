import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

import ./RowPlace.bend as P

def record(t: S.Value, n: S.Value) -> S.Value:
  S.put(49n,t,S.put(50n,n,S.blank()))

# Row n holds the new pair, whether it was spare or is new. Every other
# row stays, and the count goes up by one.
law push:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +a: Nat
  for +b: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,n,a,b) == record(S.table(P.placed(xs,n,[S.Scalar{S.bits64(a)},S.Scalar{S.bits64(b)}])),S.word(S.sum(64n,n,1n))) : S.Value}
