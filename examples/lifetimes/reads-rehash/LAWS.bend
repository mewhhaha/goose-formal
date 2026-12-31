import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./ReadBuckets.bend as R
import ./ReadCapacity.bend as Q
import ./RehashBounds.bend as U
import ./Requires.bend as Entry
import ./Semantics.bend as S

def Rows() -> Data: List<&2,List<&2,Nat>>

def fresh(c: Nat) -> Rows():
  S.repeated_cells(c,[S.Ones{32n}])

def Rehashed(+xs: Rows(), +c: Nat, v: S.Value) -> Type:
  R.Final(S.rows(xs),xs,fresh(c),c,0n,v)

def Rebuilt(+xs: Rows(), hs: Rows(), v: S.Value) -> Type:
  &w:Nat -> {Q.loop(1n+S.rows(xs),Q.record(xs,hs),1024n) == S.word(1n+w) : S.Value} &
    U.Small(1n+w) & Rehashed(xs,1n+w,v)

# The sizing loop returns a positive u32. The result is a pair of tables
# obtained by starting with all heads empty and linking every read, in order,
# through the bucket computed from its widened node, symbol and last columns.
# The trace preserves the bounds on each index, link and chosen bucket.
law rebuild:
  for +xs: Rows()
  for +hs: Rows()
  for ok: {G.eval(Entry.entry(),C.inputs(xs,hs),S.Exact{}) == S.bit(True{}) : S.Value}
  Rebuilt(xs,hs,M.run(xs,hs))
