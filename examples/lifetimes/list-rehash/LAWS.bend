import Base
import ./ListCapacity.bend as C
import ./ListCopy.bend as Copy
import ./ListGuard.bend as G
import ./ListProbe.bend as P
import ./ListSpare.bend as Spare
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./Model.bend as M
import ./RehashBounds.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rebuilt(+old: W.Rows(), +c: Nat, size: S.Value, v: S.Value) -> Type:
  &k:Nat -> {size == S.word(Z.weight(k)) : S.Value} & Q.Small(Z.weight(k)) & W.Less(1024n,1n+Z.weight(k)) &
    W.Less(Z.twice(1n+c),Z.weight(k)) & W.Less(Spare.live(old),1n+Z.weight(k)) &
    {v == P.record(Copy.rebuilt(k,old,V.cells()),c) : S.Value}

# Starting from the sentinel-filled table, copy the old live records
# in source order. The returned list_count is exactly its input value.
law rebuild:
  for +old: W.Rows()
  for +c: Nat
  for allowed: G.Allow(old,c)
  Rebuilt(old,c,C.loop(1n+S.rows(old),P.record(old,c),1024n),M.run(old,c))
