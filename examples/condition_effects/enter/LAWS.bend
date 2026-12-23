import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./GuardedStore.bend as K
import ./Model.bend as Model
import ./Requires.bend as E
import ./Semantics.bend as S

# The answer gives both records. The read after the condition uses the
# marked table, even when the link points back to the same row.
law entered:
  for +xs: List<&2,List<&2,Nat>>
  for +serial: Nat
  for +live: Nat
  for +i: Nat
  for ok: {G.eval(E.entry(),C.inputs(xs,serial,live,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,serial,live,i) == S.Good{K.answer(xs,serial,live,i)} : S.Value}

# A row that links to itself reads back the mark, not its old width.
law own:
  for +w: Nat
  for +serial: Nat
  for +live: Nat
  {Model.run([[0n,2n+w]],serial,live,0n) == S.Good{S.Pair{K.program([[0n,1n]]),K.body(1n,live)}} : S.Value}
