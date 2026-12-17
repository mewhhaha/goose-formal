import Base
import ./Semantics.bend as S
import ./ListLinks.bend as L
import ./NodeLinks.bend as J
import ./Target.bend as Target

# Wasm checks the tail against the newly published length. The
# unchecked execution theorem covers even a tail equal to the old length.
def published(+xs: List<&2,List<&2,Nat>>, +row: List<&2,S.Cell>, +i: Nat, +ends: S.Value) ->
  {L.guarded(Nat.cmp(i,1n+S.rows(xs)),L.pair(S.set_row(S.extend_cells(xs,row),i,1n,S.rows(xs)),ends)) ==
   L.pair(S.set_row(S.extend_cells(xs,row),i,1n,S.rows(xs)),ends) : S.Value}:
  +item = L.pair(S.set_row(S.extend_cells(xs,row),i,1n,S.rows(xs)),ends)
  %J.length(xs,row) : {L.guarded(Nat.cmp(i,_),item) == item : S.Value}
  L.checked(S.extend_cells(xs,row),i,1n,S.rows(xs),ends)

def Target.execution(xs,first,last,count,v,r,h,d,m):
  +xs = xs
  +last = last
  +row : List<&2,S.Cell> = [S.Scalar{v}, S.Ones{64n}]
  +ys = S.extend_cells(xs,row)
  +id = S.rows(xs)
  +tail = L.pair(S.word(id),S.word(S.sum(64n,count,1n)))
  +empty = L.pair(S.table(ys),L.pair(S.word(id),tail))
  +ends = L.pair(S.word(first),tail)
  +written = L.pair(S.set_row(ys,last,1n,id),ends)
  L.branch(L.sign(last),L.guarded(Nat.cmp(last,1n+id),written),empty,written,empty,
    published(xs,row,last,ends),{==})
